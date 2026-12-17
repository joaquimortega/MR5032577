# rv11 — Review of M16 `Equilibrium` (weighted energy, `σ_Q`, droplet `S_Q`, Ginibre)

Branch `rv/rv11-equilibrium`, base `6d20e78`. Scope: `blueprint/M16_Equilibrium.md` and
`CountingStatistics/Equilibrium.lean`, `CountingStatistics/Equilibrium/{Energy,LogKernel,Existence,Uniqueness,Basic,Ginibre}.lean`
(109 declarations, mostly `sorry`).

I read `blueprint/GUIDE_review.md`, README §1–§4, `Defs.lean` and the M16 doc, and every
M16 Lean file. I also read the Tau Ceti templates
(`BetaGas/{LogarithmicEnergy,MinimizerSupport,EquilibriumUniqueness}.lean`,
`PositiveDefinite/Kernel/Logarithmic.lean`, `Integral/ERealTruncation.lean`,
`LogarithmicPotential/{Basic,Capacity}.lean`) and the M15 doc and `Obstacle/*.lean` for the
interface. The formulas were checked against the printed PDF, pp. 3 and 11 (page images). Saff–Totik
[49] is not in `literature/`, so none of its theorem numbers is checked here.

## Mechanical checks

Scratch directory: `/tmp/claude-1000/s/569030443773/scratchpad/rv11/`.

| Check | Result |
|---|---|
| `scripts/lbuild CountingStatistics.Equilibrium` | builds; only `declaration uses 'sorry'` warnings |
| `python3 scripts/check_binders.py CountingStatistics` | 0 binders to review; every `⨅`/`∫`/`∫⁻` in M16 also read by eye (below) |
| `diffdoc.py`: doc §4 vs the Lean files (whitespace-normalised) | 109 declarations, **0 mismatches**, no name missing on either side |
| `Check.lean`: `#check` of the ~75 Mathlib / Tau Ceti names cited in doc §3 | all exist, signatures as used (e.g. `Measure.ae_fst_ne_snd_prod` needs only `NullSingletonClass ν`; `Integrable.integral_prod_left` only `SFinite` of the inner measure) |
| `Check.lean`: `rfl` unfolding of `ProbabilityMeasure.logarithmicEnergy`, `Measure.logarithmicPotential`, `CS.weightedEnergy` from a CS file | OK (Tau Ceti `module`s do not make them opaque) |
| `Check.lean`: `BulkPotential Q Qc U → IsMinOn (weightedEnergy Q) univ (equilibriumMeasure Q)` and `→ IsCompact (droplet Q)` | compile (`h.contDiff.continuous.lowerSemicontinuous`, `h.growth`): the junk branch cannot reach a statement that assumes `BulkPotential` |
| `DefsOnly2.lean`: the four definitions verbatim, in the exact shape of `Defs.lean` (`module`, `public import Mathlib`, `@[expose] public noncomputable section`, `open Classical in`) | compile without errors or warnings, so R1's claim is confirmed. A first attempt (`DefsOnly.lean`) used plain `def`s outside a `noncomputable section` and failed only with `dependsOnNoncomputable` |
| `Check2.lean`: the corollaries proposed in F5 | compile (proofs included, 5 lines each) |
| `Check2/Check4.lean`: `NullSingletonClass (dA.restrict (closedBall 0 1))` | **not** found by `inferInstance`; found after `unfold dA` (F3) |
| `Check3.lean`: `ginibre_kernelEstimates_droplet` (F1) | compiles as `interior_droplet_ginibreQ ▸ ginibre_kernelEstimates` |
| `Check5.lean`: the helper statement proposed in F7 | elaborates |
| `Check6.lean` (imports `Canonical`, `Equilibrium`, `Ginibre.Estimates`, `GinibreBulk`) | compiles: `theorem11_droplet` (U := `interior (droplet Q)`) as `theorem11_canonical hQ hE hL hLU hA hAL`; `ginibre_kernelEstimates_droplet` and `…_orthoPolys_droplet`; and the Ginibre instance of `theorem11_droplet` (non-vacuity of the restated ★) |
| `Check6.lean`: `continuous_charFun`, `continuous_edist`, `Real.hasDerivAt_log`, `intervalIntegral.integral_congr_ae`, `integral_add_measure`, `EReal.coe_toReal` | exist; `continuous_charFun` needs `[IsFiniteMeasure μ]` (see §5) |
| `Check6.lean`: `inferInstance : dA.IsOpenPosMeasure` | **fails** too (F3); the doc's explicit `haveI` is needed |
| `ginibre_check.py` (numerical quadrature and Monte Carlo) | `p_σ(z) = (|z|²-1)/2` on `𝔻̄` and `log|z|` outside (8 points, 5 digits); `Q - 2p_σ = 1` on `𝔻̄` and `> 1` outside; `Q̌ - 2p_σ = 1` everywhere; `∫|z|² dσ = 0.5001`; `L(σ,σ) = -0.2508`; `I_Q(σ) = 0.7509`; `∫₀¹ r log max(r,t) dr` matches `(t²-1)/4` and `log t/2` at 6 values of `t` |
| `closure.py`: Tau Ceti modules not yet built in the shared package | see F2 |

## Summary verdict

**M16: minor fixes.** No blocker: every one of the 109 statements is true as written, and the
definitions say what pp. 3 and 11 say (details below). There is **one major item, for the
coordinator** (F1, design and interface, not a defect of any statement). Request R1 has to be
carried out before the freeze: move the four definitions to `Defs.lean` and add the restated ★
theorems with their Ginibre non-vacuity lemma. Otherwise the stated purpose of the module (to pin
`U` to the bulk of the actual droplet) does not reach the comparator. The rest are minor.

Why F1 is graded major and not blocker: no statement is false and none has to change. The fix
moves four definitions verbatim into `Defs.lean` and adds new ★ statements. But it changes which
file holds the definitions, so it must happen **before** the `scaffold-reviewed` tag. **Do not
tag M16 before F1 is done.**

## 1. Faithfulness of the definitions

**`weightedEnergyKernel` (Energy.lean:55).** `k_Q(z,w) = ↑((Q z + Q w)/2) - ENNReal.log (edist z w)`.
- Off the diagonal it is the real number `(Q z + Q w)/2 - log|z-w|`.
- On the diagonal `ENNReal.log 0 = ⊥` and `↑c - ⊥ = ⊤`, so the kernel is `+∞`.
- The factor `1/2` is right: for a probability measure, `∬ (Q z + Q w)/2 d(μ⊗μ) = ∫ Q dμ`.
  `weightedEnergy_eq_integral_sub` states exactly `I_Q(μ) = ∫Q dμ - ∬ log|z-w|`.

This is `I_Q` of p. 11 (`∬ log 1/|z-w| + ∫ Q`). The sign also matches the heuristic on p. 11:
`∏_{j<k}|z_j-z_k|² ∏ e^{-nQ(z_j)} = exp(-n² I_Q(μ_n))` with the empirical measure off the
diagonal, so the law concentrates near the minimiser of `I_Q`.

**`weightedEnergy` (Energy.lean:149).** `⨅ a : ℝ, ↑(∫⁻ (k_Q - a)⁺ d(μ⊗μ)) + a`. The body is fully
parenthesised, so `+ a` is inside the infimum, as intended. Since `μ⊗μ` is a probability
measure, the `a`-term equals `∫ max(k_Q, a)`. It is monotone in `a` (Tau Ceti
`monotone_coe_lintegral_toENNReal_sub_add`), so the infimum is the limit as `a → -∞`:
- **`k_Q` bounded below a.e. by `a₀`.** The `a`-terms are constant for `a ≤ a₀`
  (`coe_lintegral_toENNReal_sub_add_eq_of_ae_le`). The value is `∫⁻ (k-a₀)⁺ + a₀ = ∫ k ∈ (-∞, +∞]`.
- **`k_Q` not bounded below, `∫ k⁺ < ∞`.** By monotone convergence on `min(k⁻, -a)`, the value
  is `∫ k⁺ - ∫ k⁻ ∈ [-∞, ∞)`, possibly `⊥`.
- **`∫ k⁺ = ∞`.** Every `a`-term is `⊤`, so the value is `⊤`. This includes `∞ - ∞ = +∞`.

There is no "clipped" regime, unlike BetaGas's single-shift definition. The docstring states all
of this correctly.
- **Atoms.** `μ{x} > 0` gives `(μ⊗μ){(x,x)} > 0` and the kernel is `⊤` there, so `I = ⊤`
  (`weightedEnergy_eq_top_of_atom`, true for every `Q`). This is the paper's value
  (`log 1/0 = +∞`).
- **Under lsc + (2).** The kernel has the floor `2b`, so `I_Q ∈ (-∞, +∞]` and no `∞ - ∞` occurs.

**Agreement with the paper's class (p. 11, compactly supported `μ`).** For continuous `Q`,
`weightedEnergy_eq_logarithmicEnergy_add` gives `I_Q(μ) = μ.logarithmicEnergy + ∫ Q`. Both terms
are then in `(-∞, ∞]` and `(-∞, ∞)`. The statement is false for merely lsc `Q`: if `∫ Q dμ = +∞`,
the Bochner junk `0` gives a finite right side while `I_Q = ⊤`. So continuity is the right
hypothesis there.

**`equilibriumMeasure` (Basic.lean:38).** It is the chosen minimiser over **all** probability
measures. Under lsc + (2) the minimiser exists and is unique, has finite energy, and has compact
support. `eq_equilibriumMeasure_of_isMinOn_compactSupport` is correct: `IsMinOn f s a` does not
require `a ∈ s`, and `I(μ) ≤ I(σ_Q) ≤ I(ν)` for all `ν`, because `σ_Q` lies in the class
(`isCompact_droplet`). Together with the bridge lemma, the minimiser of the paper's functional
over the paper's class is `σ_Q`. F5 proposes stating this literally.

**`droplet := supp σ_Q` (Basic.lean:45).** This is what pp. 3 and 11 mean by `S_Q`:
- p. 3 cites [49] for the droplet, and there `S_w = supp μ_w`.
- p. 11 distinguishes the *predroplet* `{Q̌ = Q}` from `S_Q` and writes `σ_Q = ΔQ 𝟙_{S_Q} dA`.
  This identifies `S_Q` with the support of `σ_Q`, up to the `ΔQ`-null set `𝒩`.

NOTEBOOK candidate 1 is confirmed.

**Junk values.** The doc's description is incomplete (F4). Only "no minimiser" gives `δ₀`. For
`Q ≡ 0` there are minimisers of energy `⊥`, for example density `∝ 1/(|z|² log²|z|)` on `|z| > e`.
Such a minimiser has `∬ log⁺ = ∞` and `∬ log⁻ < ∞`, and `equilibriumMeasure 0` is an arbitrary
one of them, with non-compact support. No main statement can see this: under `BulkPotential`
(C² + (2)) the minimiser is unique and the droplet compact (checked in Lean, table above). A
restatement with `U := interior (droplet Q)` cannot be satisfied vacuously, since its hypothesis
`BulkPotential Q Qc (interior (droplet Q))` forces the genuine droplet. Non-vacuity is shown by
`ginibre_bulkPotential_droplet`, plus `ginibre_kernelEstimates_droplet` (F1).

## 2. Truth of the statements

All 109 are true as written. The delicate ones:

- **`lowerSemicontinuous_weightedEnergy`** (needs a real floor: an infimum of lsc functions is
  not lsc in general). **`isCompact_setOf_lintegral_energyConfinement_le`** is true for every
  `b`, not only floors. **`isCompact_sublevel_weightedEnergy`** follows by Prokhorov on Polish
  `ℂ`, with `{f ≤ M}` closed by lsc and bounded by `hconf`.
- **Conditional strict PD (LogKernel).** Hypotheses: `μ` finite, `μ univ = ν univ` (so `ν` is
  finite), both atomless, and `log|z-w|` integrable for `μ⊗μ` and `ν⊗ν`. No compact support is
  needed: the pair log moment gives `∫ log(1+|z|) < ∞`
  (`integrable_log_one_add_norm_of_integrable_log_norm_sub_prod`), and with it the mixed
  integrability.
  - The atomless hypothesis is necessary. With `μ = δ₀`, `ν = δ_{1/2}` and Lean's `Real.log 0 = 0`,
    both self-integrals are `0` while `2 L(μ,ν) = 2 log ½ < 0`, so `integral_log_norm_sub_add_le`
    would be false.
  - `hdiag` in the Frullani lemma is necessary too: a charged diagonal gives `∫₁^∞ s⁻¹ ds`.
  - The Gaussian route checks out. `charFun (planarGaussian s) t = e^{-s|t|²}` (proved), and
    Mathlib's `charFun μ t = ∫ exp(i⟪x,t⟫)` with `charFun_neg = conj`. Frullani gives
    `∫₀^∞ s⁻¹(e^{-us} - e^{-s}) ds = -log u`, and `u = |z-w|²` turns it into `-2 log|z-w|`. The
    energy defect is `½ ∫ s⁻¹ ∫ |φ_μ - φ_ν|² dγ_s ds`, and its constants match the statement.
- **Existence.** `exists_weightedEnergy_lt_top` needs only measurable `Q` (uniform law on
  `𝔻̄ ∩ {|Q| ≤ n}`).
- **Compact support.** Two parts:
  - `support_subset_of_isMinOn_weightedEnergy`: the set `{x | ↑(f x + b) ≤ I}` is closed for lsc
    `f`, and is `univ` if `I = ⊤`.
  - `exists_droplet_subset_setOf_le` is true although an lsc `Q` can be unbounded above on
    compacts: on the droplet, `Q ≤ 2(I - b) + 2 log(1+‖z‖)`.
- **`weightedEnergy_le_of_le_potential` / `isMinOn_weightedEnergy_of_le_potential`.**
  - Signs. `p_μ = ∫ log‖z-w‖ dμ` (Tau Ceti, checked) `= -U_μ`, so `Q - 2p_μ = Q + 2U_μ`, the
    Frostman quantity, and the chain `I(μ) ≤ F + L_μμ ≤ ∫Q dν - 2L_μν + L_μμ ≤ I(ν)` uses exactly
    `L_μμ + L_νν ≤ 2L_μν`.
  - Junk values of `p_μ` (Bochner `0` where `log|z-·| ∉ L¹(μ)`) are harmless:
    - in `hle` they occur on a `μ`-null set (Fubini from `L_μμ` integrable);
    - in `hge` they occur on a `ν`-null set for every finite-energy `ν`, and the proof only
      integrates `hge` against such `ν`.
  - The hypotheses `hQ`, `hgrowth` are used (floor `b`, `Q ∈ L¹(ν)`).
- **Binder precedence.**
  - In `weightedEnergy` the `+ a` is inside the `⨅` on purpose (parenthesised).
  - In `integral_log_norm_sub_add_le`, `_eq_iff`, `integral_norm_charFun_sub_sq_planarGaussian`
    and both Frullani lemmas the trailing `∫ … ∂·` ends the expression, and `=`/`≤` (50) close
    the bodies (60).
  - In `lintegral_ofReal_log_one_add_inv_sq_norm_sub` the inner `∫⁻ z, … ∂α` takes the `∂α`. The
    outer one is over `volume` on `Ioi 0`; otherwise it would not typecheck.

## 3. Ginibre constants (`σ = 𝟙_{𝔻̄} dA`, `dA = dx dy/π`)

By hand, with `t = |z|`:
- `p_σ(z) = 2∫₀¹ r log max(r,t) dr`. This is `(t²-1)/2` for `t ≤ 1`, since
  `t²/2 log t + [r²/2 log r - r²/4]_t^1` gives it, and `log t` for `t > 1`.
- `Q - 2p_σ = 1` on `𝔻̄`, and `t² - log t² ≥ 1` outside (`x - log x ≥ 1`).
- `∫|z|² dσ = 2∫₀¹ r³ dr = ½`.
- `L(σ,σ) = ∫ p_σ dσ = ½(½ - 1) = -¼`, so `I_Q(σ) = ½ + ¼ = ¾`.
- With `Q̌ = ginibreQc`: `Q̌ - 2p_σ = t² - (t² - 1) = 1` inside, and
  `1 + log t² - 2 log t = 1` outside.

So `c_Q = 1`, and in Saff–Totik's normalisation `F_w = ½` and `V_w = ¾`. All are confirmed
numerically (table). The mass is `dA(𝔻̄) = 1`, consistent with `ΔQ = 1` (quarter Laplacian) in
`σ_Q = ΔQ 𝟙_{S_Q} dA`. `Defs.ginibreQc` and the sign and factor conventions are therefore right.

## 4. Findings

**F1 (major — coordinator, design/interface; Energy.lean:55, 149; Basic.lean:38, 45; doc §7 R1).**
The four definitions live in `Equilibrium/*.lean`, so no ★ statement can mention
`droplet Q`. `CSChallenge.lean` contains only `Defs.lean` and the ★ statements. As scaffolded,
M16 proves facts about `σ_Q` and `S_Q` but pins nothing in the main theorems; this is the whole
point of the module. Moving the definitions after the `scaffold-reviewed` tag would change frozen
files. **Fix, before the tag:**
- Move `weightedEnergyKernel`, `weightedEnergy`, `equilibriumMeasure` (with `open Classical in`)
  and `droplet`, verbatim with their docstrings, into a new section of `Defs.lean` ("The
  equilibrium measure and the droplet (p. 11)"). This is verified to compile with Mathlib only.
- Add to `Main.lean`/`Canonical.lean` the ★ restatements of R1. They are direct instances of the
  existing theorems, for example
  `theorem11_droplet (hQ : BulkPotential Q Qc (interior (droplet Q))) (hE : KernelEstimates Q Qc (interior (droplet Q)) (fun n => corrKernel Q n (orthoPolys Q n))) (hL : IsCompact L) (hLU : L ⊆ interior (droplet Q)) … := theorem11_canonical hQ hE hL hLU …`,
  and likewise for `theorem11_hausdorff`, `cor58`, `prop51`.
- Add the non-vacuity lemma (compiles, `Check3.lean`). Put it in a file that imports both
  `Equilibrium.Ginibre` and `Ginibre.Estimates`:
  ```lean
  theorem ginibre_kernelEstimates_droplet :
      KernelEstimates ginibreQ ginibreQc (interior (droplet ginibreQ))
        (fun n => corrKernel ginibreQ n (ginibrePoly n)) :=
    interior_droplet_ginibreQ ▸ ginibre_kernelEstimates
  ```
  The ★ use the canonical system `orthoPolys`, so add likewise
  `interior_droplet_ginibreQ ▸ ginibre_kernelEstimates_orthoPolys` (`Canonical.lean:104`).

Keep `Qc` universally quantified in these ★. M15's `obstacle` is built on
`TauCeti.IsSuperharmonicOn` (`Obstacle/Subharmonic.lean`), so it cannot go into the Mathlib-only
`Defs.lean`. A ★ with `Qc := obstacle Q` is therefore impossible in the comparator. The
`obstacle` specialisation can only be a non-★ corollary (M15 R2).

**F2 (minor — proof economy, duplication with Tau Ceti; Ginibre.lean:56–76, 92; doc §3.6, §8).**
Tau Ceti already proves the disc computations:
- **`TauCeti.circleAverage_log_norm_sub_const_eq_log_max`**
  (`circleAverage (log ‖· - a‖) c R = log (max |R| ‖c - a‖)`, module
  `TauCeti.Analysis.SpecialFunctions.Integrals.PosLog`, 1 unbuilt module, 310 lines) is
  `circleAverage_log_norm_sub_eq` up to `norm_sub_rev`.
- **`TauCeti.integral_mul_log`** (`∫ t in a..b, t * log t = …`, module
  `…Integrals.Log.Power`, 2 unbuilt modules, 234 lines) is the core of `integral_mul_log_max`.
  Using it removes the doc's §8 risk about `r² log r` at `0`.
- **`TauCeti.Probability.logarithmicPotential_uniformBallMeasure_of_norm_sub_lt` /
  `_of_le_norm_sub`** (`Probability/Distributions/Uniform/Ball/LogarithmicPotential.lean`,
  l. 105–180) are exactly `setIntegral_closedBall_log_norm_sub` and
  `logarithmicPotential_ginibreDisc`, proved by the doc's own route in ≈ 70 lines. `circularLaw`
  (`= ofReal π⁻¹ • volume.restrict (ball 0 1)`) adds `integral_norm_pow_circularLaw` (`n = 2`:
  `½`).

Importing `TauCeti.Probability.Distributions.CircularLaw` or `Uniform.Ball.LogarithmicPotential`
would build **254** more Tau Ceti modules (≈ 79k lines; their closure pulls in Lie algebras,
quadratic forms, hypergeometric functions…). That is not recommended. **Fix:**
- Import the two small modules.
- Drop `circleAverage_log_norm_sub_eq`, or keep it as a 3-line corollary.
- Shorten `integral_mul_log_max` with `TauCeti.integral_mul_log`.
- Name `Uniform/Ball/LogarithmicPotential.lean` l. 105–180 as the template of
  `setIntegral_closedBall_log_norm_sub`.

Saving ≈ 100–150 of the 550 lines estimated for `Ginibre.lean`.

**F3 (minor — proof step; doc §3.6 `weightedEnergy_ginibreDisc`, `integrable_log_norm_sub_ginibreDisc`).**
The doc relies on "σ atomless: instance for `c • volume.restrict B`". But
`NullSingletonClass (dA.restrict (closedBall 0 1))`, and likewise for `↑ginibreDisc`, is **not**
found by `inferInstance`, because `dA` is a plain `def`. It is found after `unfold dA`
(`Check4.lean`). **Fix:** add once in `Equilibrium/Ginibre.lean`
`instance : NullSingletonClass (dA : Measure ℂ) := by unfold dA; infer_instance`, and likewise
`instance : (dA : Measure ℂ).IsOpenPosMeasure`. `inferInstance` fails for that one too
(`Check6.lean`); the doc already supplies the `haveI` in `support_dA_restrict_closedBall`, and one
instance would serve both places. Or add the corresponding `haveI` lines to the doc.

**F4 (minor — docstring; Basic.lean:22–23, 33–37).** The text "without a minimiser,
`equilibriumMeasure Q` is `δ₀` (and `droplet Q = {0})`" is literally true but misleading. For
`Q ≡ 0` (no growth) minimisers exist, all of energy `⊥` (see §1). The chosen one is arbitrary,
with non-compact support. **Fix:** "If `Q` violates the hypotheses, `equilibriumMeasure Q` is
unspecified: an arbitrary minimiser if one exists (e.g. for `Q ≡ 0` every atomless `μ` with
`∬ log⁺|z-w| = ∞ > ∬ log⁻|z-w|` has energy `⊥`), `δ₀` otherwise. Under `BulkPotential` it is the
unique minimiser."

**F5 (minor — faithfulness at statement level; Basic.lean after l. 120).** The paper's
minimisation problem (p. 11: `∬ log 1/|z-w| + ∫ Q` over the compactly supported class) currently
holds only as the combination of two lemmas. Stating it literally costs 10 lines. Both theorems
compile with full proofs (`Check2.lean`):
```lean
/-- **The equilibrium problem of p. 11, literally**: a minimiser of
`∬ log (1 / |z - w|) dμ dμ + ∫ Q dμ` over the compactly supported probability measures is `σ_Q`. -/
theorem eq_equilibriumMeasure_of_isMinOn_logarithmicEnergy_add {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {μ : ProbabilityMeasure ℂ} (hμc : IsCompact (μ : Measure ℂ).support)
    (hμ : IsMinOn (fun ν : ProbabilityMeasure ℂ =>
        ν.logarithmicEnergy + ((∫ z, Q z ∂(ν : Measure ℂ) : ℝ) : EReal))
      {ν : ProbabilityMeasure ℂ | IsCompact (ν : Measure ℂ).support} μ) :
    μ = equilibriumMeasure Q := by
  refine eq_equilibriumMeasure_of_isMinOn_compactSupport hQ.lowerSemicontinuous hgrowth
    (isMinOn_iff.mpr fun ν hν => ?_)
  rw [weightedEnergy_eq_logarithmicEnergy_add hQ hμc, weightedEnergy_eq_logarithmicEnergy_add hQ hν]
  exact isMinOn_iff.mp hμ ν hν

theorem isMinOn_logarithmicEnergy_add_equilibriumMeasure {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    IsMinOn (fun ν : ProbabilityMeasure ℂ =>
        ν.logarithmicEnergy + ((∫ z, Q z ∂(ν : Measure ℂ) : ℝ) : EReal))
      {ν : ProbabilityMeasure ℂ | IsCompact (ν : Measure ℂ).support} (equilibriumMeasure Q) := by
  refine isMinOn_iff.mpr fun ν hν => ?_
  rw [← weightedEnergy_eq_logarithmicEnergy_add hQ hν,
    ← weightedEnergy_eq_logarithmicEnergy_add hQ (isCompact_droplet hQ.lowerSemicontinuous hgrowth)]
  exact isMinOn_iff.mp (isMinOn_equilibriumMeasure hQ.lowerSemicontinuous hgrowth) ν (mem_univ ν)
```
The `hμc` hypothesis is needed only to rewrite `μ`'s own value.

**F6 (minor — hypotheses and proof text; Energy.lean:284–287, doc §3.1).**
`weightedEnergy_eq_top_of_logarithmicEnergy_eq_top` uses continuity only through "`Q` is bounded
below on the compact support". `LowerSemicontinuous Q` suffices, which is an optional
generalisation (no unused-hypothesis issue). The doc's ⊤-case should spell out the EReal step:
- `logarithmicEnergy` unfolds by `rfl` (checked) or `logarithmicEnergy_def`.
- `iInf_le _ (a + M)` gives `⊤ ≤ ↑(∫⁻ (-log edist - (a+M))⁺) + ↑(a+M)`, so that lower integral
  is `⊤` (`EReal.add_lt_top`/`EReal.coe_ennreal_eq_top_iff`).
- Then `lintegral_mono_ae` with the a.e. bound
  `(k - a)⁺ ≥ (-log edist - (a+M))⁺` on `K ×ˢ K`. On the diagonal both sides are `⊤`.

**F7 (minor — proof length; Uniqueness.lean:71, doc §3.4).** The proof of
`weightedEnergy_le_of_le_potential`, as described, is ≈ 80–100 lines: the case split, two
`NullSingletonClass` instances, six integrability facts, `toMeasure_prod` rewrites, and the final
`linarith`. That exceeds the ~60-line budget. **Fix:** split off the real-number core (the
statement elaborates, `Check5.lean`) and derive the EReal statement from it in ≈ 30 lines:
```lean
theorem integral_sub_le_of_le_potential {μ ν : Measure ℂ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] {Q : ℂ → ℝ}
    (hQμ : Integrable Q μ) (hQν : Integrable Q ν)
    (hμμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hνν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν)) {F : ℝ}
    (hge : ∀ z, F ≤ Q z - 2 * μ.logarithmicPotential z)
    (hle : ∀ᵐ z ∂μ, Q z - 2 * μ.logarithmicPotential z ≤ F) :
    (∫ x, Q x ∂μ) - ∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ ≤
      (∫ x, Q x ∂ν) - ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν
```
`integral_mul_log_max` is also above budget unless F2 is applied.

**F8 (minor — NOTEBOOK bookkeeping; doc §6 item 4 vs M15 doc §6 O3).** Both say that "the
predroplet equals `S_Q ∪ 𝒩`, `σ_Q(𝒩) = 0`" is vacuous with `S_Q = supp σ_Q`, and that the
intended content is `ΔQ = 0` a.e. on `{Q̌ = Q} \ S_Q`, i.e. `σ_Q = ΔQ 𝟙_{predroplet} dA`. The two
formulations are equivalent, since `ΔQ ≥ 0` a.e. on the coincidence set. **Fix:** make one
NOTEBOOK entry. It should also say that its premise `S_Q ⊆ {Q̌ = Q}` is not formalized for
general `Q`: it is target (F4) of M16 §5, and there is no lemma linking `droplet` to
`predroplet`/`obstacle` except for Ginibre.

**F9 (minor — M15/M16 glue).** Equilibrium does not import Obstacle, so neither module has
`droplet ginibreQ = predroplet ginibreQ` (both are `closedBall 0 1`) or
`obstacle ginibreQ - 2 * (equilibriumMeasure ginibreQ).logarithmicPotential z = 1` (from
`obstacle_ginibreQ` and `ginibreQc_sub_two_mul_logarithmicPotential`). **Fix:** two one-line
lemmas in a file that imports both, next to `ginibre_kernelEstimates_droplet` (F1). This is the
Ginibre case of `Q̌ + 2U_Q = c_Q` with the true `Q̌`.

**F10 (minor — doc text; doc header and §1.3).**
- §1.3, "Our reading of the 6–10k survey figure (not checked against the survey)…": the doc
  refers to an external figure it cannot substantiate. Replace it with the explicit §5 estimates,
  or delete it.
- The header's "Saff–Totik theorem numbers … unchecked" should be repeated wherever a NOTEBOOK
  entry cites I.3.3 or II.3.2. The book is not in `literature/`.

## 5. Proof completeness (doc §3)

Apart from F3, F6 and F7, a literal implementer can follow §3. Every step names its template and
its lemmas. All of the ~80 names I checked (`Check.lean`, `Check6.lean`; that covers every
non-template step of §3) exist with the signatures used. One ordering detail: in
`integral_log_norm_sub_add_eq_iff`, `ν` is finite only through `hmass`, and `continuous_charFun`
already needs `[IsFiniteMeasure ν]` (for `Continuous.ae_eq_iff_eq`). The doc invokes "`ν` finite
from `hmass`" only at the final `ext_of_charFun`, so establish
`haveI : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩` first.
- The ports of `ERealTruncation`, `Capacity`, `LogarithmicEnergy`, `MinimizerSupport`,
  `EquilibriumUniqueness` and `Logarithmic` are mechanical: I compared each M16 statement with its
  template, and they agree up to `|x-y| ↦ ‖z-w‖`, `gaussianReal 0 (2s) ↦ planarGaussian s`.
- In the new pieces (`tendsto_energyConfinement`, `exists_log_one_add_norm_le`,
  `weightedEnergy_eq_integral_sub`, `exists_droplet_subset_setOf_le`, the Ginibre file) the
  constants are explicit and correct:
  - `f ≥ η log|z| - log 2` for `|z| ≥ max R 1`;
  - `c = η⁻¹`, `M = log(1 + max R 1) + log 2 + |b + log 2|/η`;
  - `integral_mul_log_max` with `F r = r²/2 log r - r²/4`.
- Size estimates (≈ 2900 lines) are plausible, minus F2's saving.

## 6. NOTEBOOK candidates (doc §6)

| # | Status |
|---|---|
| 1. `S_Q := supp σ_Q` (pp. 3, 11) | **confirmed** (C). p. 3 defers to [49] (`S_w = supp μ_w`); p. 11 distinguishes predroplet and `S_Q` |
| 2. Minimisation class (p. 11) | **confirmed** (C). Formalized with all probability measures plus `eq_equilibriumMeasure_of_isMinOn_compactSupport`; F5 makes the agreement a single theorem |
| 3. Normalisation vs Saff–Totik | **confirmed** for `Q_ST = Q/2` (`I_w = ∬ log 1/|z-t| + 2∫Q_ST`), `c_Q = 2F_w`, admissibility from (2) (`|z|e^{-Q/2} ≤ |z|^{-η}`), Ginibre `F_w = ½`, `V_w = ¾`. The theorem number I.1.3 is not checked (book unavailable) |
| 4. "`𝒩` of `σ_Q`-measure 0" vacuous | **confirmed**; merge with M15 O3 (F8) |
| 5. Constants of `dσ_Q = ΔQ̌ dA = ΔQ 𝟙_{S_Q} dA` | **confirmed**: `ΔQ̌ dA = ¼·2·Δ_std p_σ dx dy/π = σ` since `Δ_std p_σ = 2πσ`; Ginibre mass `1` |
| 6. `Q̌ + 2U_Q = c_Q` for Ginibre | **confirmed** (hand computation and numerics, §3). It also confirms `Defs.ginibreQc` |

No new candidate. (p. 3's `½ΔQ` on `∂S_Q` holds only at regular boundary points, but that is M12's
business, not M16's.)

## 7. Requests of the doc (§7)

- **R1:** endorsed, and upgraded to F1 (do it before the tag). Use `Qc` free in the ★.
- **R2:** consistent. M15 uses no `CS.logPotential`; add the glue of F9.
- **R3:** optional, fine.
- **R4:** endorsed. `CountingStatistics.lean` does not import `Equilibrium` yet, and the README
  does not list M16 yet.
