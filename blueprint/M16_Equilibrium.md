# M16 — The equilibrium measure and the droplet (`CountingStatistics/Equilibrium.lean`)

> **Quality pass (December 2026, `blueprint/QUALITY_PASS.md`).** The anonymous instances
> `NullSingletonClass dA` and `dA.IsOpenPosMeasure` of `Equilibrium/Ginibre.lean` (F3) were
> removed: Lean infers them from the Haar instance `CS.isAddHaarMeasure_dA` (`Kernel.lean`).

**Paper pages.** p. 3 (the droplet `S_Q`, "the eigenvalues accumulate on a compact set"), p. 11
(the energy `I_Q`, the equilibrium measure `σ_Q`, `dσ_Q = ΔQ̌ dA = ΔQ 𝟙_{S_Q} dA`,
`Q̌ + 2U_Q = c_Q`), and (2) (growth). Reference [49] = Saff–Totik, *Logarithmic Potentials with
External Fields*, Thm I.1.3 (existence, uniqueness, compact support), with their `Q_ST = Q/2`.
(Further Saff–Totik theorem numbers cited below, I.3.3 and II.3.2, are from memory and unchecked.)

**Status.** Scaffold compiles (`scripts/lbuild CountingStatistics.Equilibrium`, only
`declaration uses 'sorry'` warnings). Definitions implemented. Proved already: the kernel basics,
`coe_two_mul_le_weightedEnergyKernel`, `exists_le_energyConfinement`,
`weightedEnergy_le_lintegral_sub_add`, `weightedEnergy_ne_bot`,
`nullSingletonClass_of_weightedEnergy_ne_top`, `ae_fst_ne_snd_of_weightedEnergy_ne_top`,
`charFun_planarGaussian`, `isOpenPosMeasure_stdGaussian`, `isOpenPosMeasure_planarGaussian`,
`integrable_exp_neg_mul_norm_sq_sub`, `log_one_add_inv_sq_nonneg`,
`integral_log_norm_sub_prod_swap`, `integrable_log_norm_sub_prod_swap_iff`,
`weightedEnergy_lt_top_of_isMinOn`, `isMinOn_weightedEnergy_of_le_potential`, every theorem of
`Basic.lean` except `exists_droplet_subset_setOf_le`, `dA_closedBall_zero_one`, the instance
`isProbabilityMeasure_dA_restrict_closedBall`, `droplet_ginibreQ`, `interior_droplet_ginibreQ`,
`ginibre_bulkPotential_droplet`.

**Depends on.**
* M00 `Defs.lean`: `CS.dA`, `CS.ginibreQ`, `CS.ginibreQc`, `CS.BulkPotential` (the field `growth`).
* M07 `Ginibre/Basic.lean`: `CS.ginibre_bulkPotential` (only in `Equilibrium/Ginibre.lean`).
* Tau Ceti (imported directly, each module built in the shared package):
  `MeasureTheory.Integral.ERealTruncation` (`MeasureTheory.coe_lintegral_toENNReal_sub_add_eq_of_ae_le`,
  `MeasureTheory.monotone_coe_lintegral_toENNReal_sub_add`,
  `MeasureTheory.iInf_coe_lintegral_toENNReal_sub_add_eq_integral`),
  `MeasureTheory.Measure.LowerSemicontinuousLintegral`
  (`TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure`,
  `TauCeti.isClosed_setOfPred_lintegral_le_probabilityMeasure`),
  `MeasureTheory.Measure.Prod.Diagonal` (`MeasureTheory.Measure.ae_fst_ne_snd_prod`,
  `MeasureTheory.ProbabilityMeasure.ae_fst_ne_snd_prod`),
  `MeasureTheory.Measure.LogarithmicPotential.Capacity`
  (`MeasureTheory.ProbabilityMeasure.logarithmicEnergy`, `…logarithmicEnergy_eq_lintegral_sub_add`,
  `…logarithmicEnergy_eq_integral`, `…integrable_log_dist_of_logarithmicEnergy_ne_top`,
  `…nullSingletonClass_of_logarithmicEnergy_ne_top`, `…le_logarithmicEnergy_of_ae_le`),
  `MeasureTheory.Measure.LogarithmicPotential.Basic` (`MeasureTheory.Measure.logarithmicPotential`,
  `…logarithmicPotential_def`),
  `Analysis.Bochner.CharFun.Basic` (`TauCeti.integrable_charFun_mul_conj_charFun`,
  `TauCeti.integrable_norm_charFun_sub_sq`; Mathlib's `continuous_charFun`),
  `Analysis.SpecialFunctions.Integrals.FrullaniExp` (`Real.integral_Ioi_inv_mul_exp_neg_mul_sub`,
  `Real.integrableOn_inv_mul_exp_neg_mul_sub`, `Real.integral_Ioi_abs_inv_mul_exp_neg_mul_sub`),
  `Analysis.SpecialFunctions.Log.PosLog` (`Real.log_one_add_le_abs_log_add_log_two`),
  `Analysis.SpecialFunctions.Pow.Bounds` (`TauCeti.one_add_norm_add_le`),
  `MeasureTheory.Integral.Prod.Swap` (`MeasureTheory.integral_prod_swap_comp_sub`),
  `MeasureTheory.Measure.Typeclasses.NullSingletonClass` (instances for `+`, `•`),
  `Analysis.SpecialFunctions.Integrability.Log` (`TauCeti.locallyIntegrable_log_norm`,
  `TauCeti.locallyIntegrable_log_norm_sub`), `Probability.ConditionalProbability`
  (`ProbabilityTheory.cond_prod_cond`), `MeasureTheory.Integral.PolarCoord`
  (`TauCeti.integral_annulus_eq_integral_circleMap`), `MeasureTheory.Integral.Circle.Average`
  (`TauCeti.circleAverage_eq_integral_neg_pi_pi`), `Topology.Instances.EReal`, `Data.EReal.Operations`.
* Templates (read, not imported; every port below names its template):
  `TauCeti/Probability/Distributions/BetaGas/{LogarithmicEnergy,MinimizerSupport,EquilibriumUniqueness}.lean`
  and `TauCeti/Analysis/PositiveDefinite/Kernel/Logarithmic.lean`.

**Provides.** `CS.weightedEnergyKernel`, `CS.energyConfinement`, `CS.weightedEnergy`,
`CS.equilibriumMeasure`, `CS.droplet`, `CS.isMinOn_equilibriumMeasure`,
`CS.eq_equilibriumMeasure_of_isMinOn`, `CS.eq_equilibriumMeasure_of_isMinOn_compactSupport`,
`CS.isCompact_droplet`, `CS.droplet_nonempty`, `CS.weightedEnergy_equilibriumMeasure_lt_top`,
`CS.weightedEnergy_equilibriumMeasure_ne_bot`, `CS.existsUnique_isMinOn_weightedEnergy`,
`CS.isMinOn_weightedEnergy_of_le_potential`, `CS.integral_log_norm_sub_add_le`,
`CS.equilibriumMeasure_ginibreQ`, `CS.droplet_ginibreQ`, `CS.interior_droplet_ginibreQ`,
`CS.ginibre_bulkPotential_droplet`, `CS.ginibreQc_sub_two_mul_logarithmicPotential`.

## 1. Overview

### 1.1 What is formalized

For `Q : ℂ → ℝ` **lower semicontinuous** with the growth condition (2) in the form of
`BulkPotential.growth`,

    (G)  ∃ η > 0, ∃ R, ∀ z, R ≤ ‖z‖ → (1 + η) log ‖z‖² ≤ Q z,

the weighted energy `I_Q` has a unique minimizer `σ_Q` among **all** Borel probability measures on
`ℂ`; `I_Q(σ_Q)` is finite; `S_Q := supp σ_Q` is compact and nonempty; `σ_Q` is also the unique
minimizer over the compactly supported probability measures (the class of p. 11). For
`Q = |z|²`: `σ_Q = 𝟙_{𝔻̄} dA`, `S_Q = 𝔻̄`, `S̊_Q = 𝔻` (the `U` of `ginibre_bulkPotential`),
`I_Q(σ_Q) = 3/4`, and `Q̌ + 2U_Q = 1` everywhere. Lower semicontinuity is weaker than the paper's
`C²` (minimal hypotheses); all theorems pass `hQ.contDiff.continuous.lowerSemicontinuous` and
`hQ.growth` from a `BulkPotential`.

Consequence for the main theorems: they hold for every `U` with `BulkPotential Q Qc U`; the
restatement with `U := interior (droplet Q)` needs no new proof (Request R1), and
`ginibre_bulkPotential_droplet` shows it is non-vacuous.

### 1.2 Route: redo for `ℂ`, mirroring BetaGas file by file

Tau Ceti's BetaGas development is hard-typed to `ℝ` (`V : ℝ → ℝ`, `ProbabilityMeasure ℝ`,
`|x - y|`, `gaussianReal`, Lebesgue on `[0, 1]`) and is a pinned dependency we cannot edit. We
**redo it for `ℂ`** in the project, file by file, with the replacements

| BetaGas (ℝ) | M16 (ℂ) |
|---|---|
| `logarithmicEnergyKernel V`, kernel `(V x+V y)/2 - ENNReal.log (ofReal |x-y|)` | `weightedEnergyKernel Q`, `(Q z+Q w)/2 - ENNReal.log (edist z w)` (`V = Q`) |
| `logarithmicConfinement V x = V x/2 - log(1+|x|)` | `energyConfinement Q z = Q z/2 - log(1+‖z‖)` |
| `logarithmicEnergy V` (shift by `sInf range`) | `weightedEnergy Q` (infimum over all levels, as Tau Ceti's `Capacity.lean`) |
| growth `c ≤ V x / log |x|` eventually, `c > 2` | (G); `c = 2(1+η)` |
| `|x - y|`, `(x - y)²` | `‖z - w‖`, `‖z - w‖²` |
| `gaussianReal 0 (2s)`, `charFun_gaussianReal`, `gaussianReal_absolutelyContinuous'` | `planarGaussian s = (stdGaussian ℂ).map (√(2s) • ·)`, `charFun_planarGaussian`, `isOpenPosMeasure_planarGaussian` |
| competitor `volume[|[0,1] ∩ {|V| ≤ n}]` | `volume[|closedBall 0 1 ∩ {|Q| ≤ n}]` |
| `integrable_log_abs_sub_restrict_Icc_prod` | `integrable_log_norm_sub_restrict_closedBall_prod` |

Why not a general finite-dimensional inner product space `E`: only `ℂ` is needed; on `ℂ` all
instances are concrete (no `MeasureSpace` diamond for `volume`, `stdGaussian ℂ` and its
open-positivity are already proved in the scaffold); the proofs are norm-based, so a later
generalisation (and an upstream PR to Tau Ceti) is mechanical (Request R3).

**Energy convention (junk values).** `weightedEnergy Q μ := ⨅ a : ℝ, ↑(∫⁻ (k_Q - a)⁺ d(μ⊗μ)) + a`,
the definition of Tau Ceti's unweighted `ProbabilityMeasure.logarithmicEnergy` applied to the
weighted kernel. It equals the extended integral `∫ k_Q d(μ⊗μ)` when `∫ k_Q⁺ < ∞` (value in
`[-∞, ∞)`), and `⊤` otherwise (convention `∞ - ∞ = +∞`); there is no "clipped" regime as in
BetaGas's single-shift definition. It is **not** defined as `logarithmicEnergy μ + ∫ Q dμ`, whose
Bochner integral is junk `0` when `Q ∉ L¹(μ)`. Under (G) the kernel has the floor `2b`
(`b` a floor of the confinement term), and `weightedEnergy_eq_lintegral_sub_add` recovers
BetaGas's form; every BetaGas proof that unfolds `logarithmicEnergy_def` uses that lemma instead.
For compactly supported `μ` and continuous `Q`, `weightedEnergy_eq_logarithmicEnergy_add` proves
`I_Q(μ) = μ.logarithmicEnergy + ∫ Q dμ`, the formula of p. 11 with Tau Ceti's energy.

**Potential convention.** We use Tau Ceti's `Measure.logarithmicPotential μ z = ∫ log ‖z - w‖ dμ(w)`
(Bochner; junk `0` if not integrable), i.e. `p_μ = -U_μ` with the paper's `U_μ`. So `2U + Q`
reads `Q - 2 p_μ`.

### 1.3 Files and size estimates (Lean lines when finished)

| File | Content | Template (lines) | Estimate |
|---|---|---|---|
| `Equilibrium/Energy.lean` | kernel, confinement, energy, LSC, compact sublevels, finite energy, bridge | `LogarithmicEnergy.lean` l. 1–800 | 750 |
| `Equilibrium/LogKernel.lean` | planar Gaussian, Frullani superposition, mixed integrability, strict PD/concavity | `Logarithmic.lean` (596) + `Integrability/Log.lean` l. 186–240 | 700 |
| `Equilibrium/Existence.lean` | competitor, existence, compact support | `LogarithmicEnergy.lean` l. 709–800, `MinimizerSupport.lean` (246) | 400 |
| `Equilibrium/Uniqueness.lean` | uniqueness, sufficiency criterion | `EquilibriumUniqueness.lean` (125) | 280 |
| `Equilibrium/Basic.lean` | `equilibriumMeasure`, `droplet`, main theorems | — | 170 |
| `Equilibrium/Ginibre.lean` | disc potential, minimality, droplet | — | 550 |
| `Equilibrium.lean` | umbrella | — | 35 |
| **Total** | | | **≈ 2900** |

Our reading of the 6–10k survey figure (not checked against the survey): it would correspond to
including the Frostman identities and `σ_Q = ΔQ 𝟙_{S_Q} dA` for `C²` `Q`; the estimates of §5 for
those later targets add up to roughly that range.

Tau Ceti files of the task not used: `BetaGas/FreeEnergyLowerBound.lean` and
`BetaGas/Normalizability.lean` concern the finite-`n` beta gas (Gibbs lower bound for the partition
function, integrability of the weight), not the minimization problem; `BetaGas/EffectivePotential.lean`
is only the template of the later target (F1)–(F2) of §5.

## 2. Notation

`ν₂ := (μ.prod μ).toMeasure = μ.toMeasure.prod μ.toMeasure` (`ProbabilityMeasure.toMeasure_prod`);
`k := weightedEnergyKernel Q`; `f := energyConfinement Q`; `L(α, β) := ∫ log ‖z.1 - z.2‖ ∂α.prod β`;
`B := closedBall (0 : ℂ) 1`; `σ := dA.restrict B`. EReal arithmetic: `x - y = x + -y` definitionally
(used by `.ereal_add` lemmas), `(⊤ - a).toENNReal = ⊤`, `EReal.coe_toReal (h₁ : x ≠ ⊤) (h₂ : x ≠ ⊥)`.

## 3. Proofs

### 3.1 `Equilibrium/Energy.lean`

**Kernel basics** (proved): `weightedEnergyKernel_diag` (`edist x x = 0`, `ENNReal.log 0 = ⊥`,
`↑c - ⊥ = ⊤`), `weightedEnergyKernel_of_ne` (`edist_dist`, `dist_eq_norm`,
`ENNReal.log_ofReal_of_pos`, `EReal.coe_sub`), `_swap`, `_ne_bot`.

**`lowerSemicontinuous_weightedEnergyKernel`** — template `lowerSemicontinuous_logarithmicEnergyKernel`.
`hsum := (hQ.comp continuous_fst).add (hQ.comp continuous_snd)`;
`hhalf := (continuous_id.div_const 2).comp_lowerSemicontinuous hsum (fun _ _ h => div_le_div_of_nonneg_right h (by norm_num))`;
the log term: `hlog : Continuous fun z : ℂ × ℂ => ENNReal.log (edist z.1 z.2) :=
ENNReal.continuous_log.comp continuous_edist`; conclude
`(continuous_coe_real_ereal.comp_lowerSemicontinuous hhalf EReal.coe_strictMono.monotone).ereal_add hlog.neg.lowerSemicontinuous`.

**`measurable_weightedEnergyKernel`** — `(((hQ.comp measurable_fst).add (hQ.comp measurable_snd)).div_const 2).coe_real_ereal.add hlog.neg.measurable`.

**`lowerSemicontinuous_energyConfinement`, `measurable_energyConfinement`** — templates
`lowerSemicontinuous_logarithmicConfinement`, `measurable_logarithmicConfinement` with
`continuous_log_one_add_norm : Continuous fun z : ℂ => Real.log (1 + ‖z‖) :=
(continuous_const.add continuous_norm).log fun z => (by positivity : (0:ℝ) < 1 + ‖z‖).ne'`.

**`coe_energyConfinement_add_le_kernel`** — template `coe_logarithmicConfinement_add_le_kernel`.
Diagonal: RHS `= ⊤` (`simp`). Off it, `weightedEnergyKernel_of_ne`, `EReal.coe_le_coe_iff`; with
`hdist : ‖x - y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖)` (from `norm_sub_le x y` and
`mul_nonneg (norm_nonneg x) (norm_nonneg y)`, `nlinarith`), `Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 h)) hdist`,
`Real.log_mul`, unfold `energyConfinement`, `linarith`.

**`tendsto_energyConfinement`** (new). Obtain `η, hη, R, hR`. Put `R₁ := max R 1`. For `‖z‖ ≥ R₁`:
`‖z‖ > 0`; `Q z ≥ (1+η) log ‖z‖² = 2(1+η) log ‖z‖` (`Real.log_pow`); `1 + ‖z‖ ≤ 2‖z‖`, so
`log (1 + ‖z‖) ≤ log 2 + log ‖z‖` (`Real.log_le_log`, `Real.log_mul`); hence
`f z ≥ η log ‖z‖ - log 2`. Eventually-ness: `tendsto_norm_cocompact_atTop.eventually_ge_atTop R₁`.
Lower function tends to `atTop`:
`((Real.tendsto_log_atTop.comp tendsto_norm_cocompact_atTop).const_mul_atTop hη).atTop_add tendsto_const_nhds`
(with constant `-log 2`); conclude `tendsto_atTop_mono'`.

**`bddBelow_range_energyConfinement`** — template `bddBelow_range_logarithmicConfinement`
verbatim (`mem_cocompact`, `LowerSemicontinuousOn.exists_isMinOn (insert_nonempty 0 K) (hK.insert 0)`).

**`weightedEnergy_eq_lintegral_sub_add`** — template Capacity `logarithmicEnergy_eq_lintegral_sub_add`
verbatim: `le_antisymm (iInf_le _ a) (le_iInf fun c => ?_)`; if `c ≤ a`,
`(coe_lintegral_toENNReal_sub_add_eq_of_ae_le hca ha).ge`; if `a ≤ c`,
`monotone_coe_lintegral_toENNReal_sub_add _ _ hac` (both need `IsProbabilityMeasure ν₂`, an instance).

**`coe_le_weightedEnergy`** — template Capacity `le_logarithmicEnergy_of_ae_le` with `c = ↑a`,
`hc = ae_of_all _ ha` (`le_iInf`; for a level `a' ≥ a` the term is `≥ a'`, for `a' < a` it is
`≥ ((↑a - a').toENNReal) + a' = a`).

**`lowerSemicontinuous_weightedEnergy`** — rewrite
`funext fun μ => weightedEnergy_eq_lintegral_sub_add μ (ae_of_all _ ha)`; then template
`lowerSemicontinuous_logarithmicEnergy`: the integrand
`z ↦ (k z - a).toENNReal` is LSC (BetaGas private `lowerSemicontinuous_logarithmicEnergyKernel_sub_toENNReal`:
`simp only [sub_eq_add_neg, ← EReal.coe_neg]; EReal.continuous_toENNReal.comp_lowerSemicontinuous ((lowerSemicontinuous_weightedEnergyKernel hQ).ereal_add lowerSemicontinuous_const) (fun _ _ h => EReal.toENNReal_le_toENNReal h)`);
`hprod := ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)`;
`(TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure hint).comp hprod`, then
`(continuous_coe_ennreal_ereal.comp_lowerSemicontinuous _ EReal.coe_ennreal_strictMono.monotone).ereal_add lowerSemicontinuous_const`.
(The floor is necessary: without it the infimum of LSC functions need not be LSC.)

**`lintegral_energyConfinement_le_weightedEnergy`** — template
`lintegral_logarithmicConfinement_le_logarithmicEnergy`, with
`weightedEnergy_eq_lintegral_sub_add μ (ae_of_all _ (coe_two_mul_le_weightedEnergyKernel hb))`.

**`isCompact_setOf_lintegral_energyConfinement_le`**, **`isCompact_sublevel_weightedEnergy`** —
templates `isCompact_setOf_lintegral_logarithmicConfinement_le` (Prokhorov:
`isCompact_closure_of_isTightMeasureSet`, `isTightMeasureSet_iff_exists_isCompact_measure_compl_le`,
`mul_meas_ge_le_lintegral`, `TauCeti.isClosed_setOfPred_lintegral_le_probabilityMeasure`) and
`isCompact_sublevel_logarithmicEnergy` (floor `b` from `bddBelow_range_energyConfinement`, floor
`2b` of the kernel for `lowerSemicontinuous_weightedEnergy`) verbatim.

**`weightedEnergy_eq_top_of_atom`** — `iInf_eq_top.mpr fun a => ?_`; the term at `a` is `⊤` because
`∫⁻ (k - a).toENNReal ∂ν₂ ≥ ∫⁻ over {(x,x)} = ⊤ · μ{x}² = ⊤` (template Capacity
`logarithmicEnergy_eq_top_of_atom`: `lintegral_singleton`, `toMeasure_prod`,
`← singleton_prod_singleton`, `Measure.prod_prod`, `simp [hx]`, `setLIntegral_le_lintegral`); then
`EReal.coe_ennreal_top`, `EReal.top_add_coe`.

**`ae_nonneg_and_weightedEnergy_eq_lintegral_ofReal_add`** — template the BetaGas private
`ae_nonneg_and_logarithmicEnergy_eq_lintegral_ofReal_add`, with
`weightedEnergy_eq_lintegral_sub_add μ (ae_of_all _ ha)` and `weightedEnergyKernel_of_ne`.

**`weightedEnergy_eq_integral_sub`** (no floor needed). Let
`g z := (Q z.1 + Q z.2)/2 - log ‖z.1 - z.2‖`. `Integrable g ν₂` from
`((hQ.comp_fst _).add (hQ.comp_snd _)).div_const 2 |>.sub hlog` (after `toMeasure_prod`).
`k = ↑g` `ν₂`-a.e. (`hne`, `weightedEnergyKernel_of_ne`). Then
`MeasureTheory.iInf_coe_lintegral_toENNReal_sub_add_eq_integral hg hk` gives
`weightedEnergy Q μ = ↑(∫ g ∂ν₂)`, and `∫ g = ∫ Q - L(μ,μ)` by `integral_sub`, `integral_div`,
`integral_add`, `integral_fun_fst`, `integral_fun_snd`, `probReal_univ`, `ring` (tail of BetaGas
`logarithmicEnergy_eq_integral_sub`).

**`integrable_energyConfinement_of_weightedEnergy_ne_top`** — template verbatim.

**`exists_log_one_add_norm_le`** (new). `c := η⁻¹`,
`M := Real.log (1 + max R 1) + Real.log 2 + |b + Real.log 2| / η`. For `‖z‖ ≥ max R 1`: from the
computation of `tendsto_energyConfinement`, `log ‖z‖ ≤ (f z + log 2)/η`, so
`log (1+‖z‖) ≤ log 2 + (f z - b)/η + (b + log 2)/η ≤ c (f z - b) + M`. Otherwise
`log (1+‖z‖) ≤ log (1 + max R 1) ≤ M` and `c (f z - b) ≥ 0` (`hb`).

**`integrable_of_weightedEnergy_ne_top`** — template `integrable_of_logarithmicEnergy_ne_top` with
`exists_log_one_add_norm_le` in place of the private `exists_log_one_add_abs_le`:
`log (1+‖·‖)` is dominated by `c (f - b) + M` (integrable), and `Q = 2 (f + log (1 + ‖·‖))`.

**`integrable_log_norm_sub_of_weightedEnergy_ne_top`** — template
`integrable_log_abs_sub_of_logarithmicEnergy_ne_top` with the two helpers above.

**`weightedEnergy_eq_logarithmicEnergy_add`** (new). `K := supp μ` compact, `μ Kᶜ = 0`
(`Measure.measure_compl_support`), so `ν₂`-a.e. `z ∈ K ×ˢ K`. `M := sup_K |Q|`
(`hμ.exists_bound_of_continuousOn hQ.continuousOn`). `Q` is `μ`-integrable (bounded on `K`,
`Integrable.mono'` with `integrable_const M`).
*Case `μ.logarithmicEnergy = ⊤`* (helper **`weightedEnergy_eq_top_of_logarithmicEnergy_eq_top`**,
≈ 50 lines). For every level `a`, `ν₂`-a.e.
`(k z - a)⁺ ≥ (-ENNReal.log (edist z.1 z.2) - (a + M))⁺` (since `(Q z.1 + Q z.2)/2 ≥ -M` on
`K ×ˢ K`), so the `a`-term of `weightedEnergy` is `≥` the `(a+M)`-term of
`μ.logarithmicEnergy` minus `M`, which is `⊤` (`iInf_le`). Hence `weightedEnergy = ⊤` and the RHS
is `⊤ + ↑∫Q = ⊤`.
*Case `≠ ⊤`.* `μ` is atomless (`nullSingletonClass_of_logarithmicEnergy_ne_top`);
`log dist` is `ν₂`-integrable (`integrable_log_dist_of_logarithmicEnergy_ne_top μ hK.isBounded hμK h`);
`dist z.1 z.2 = ‖z.1 - z.2‖`. Then `weightedEnergy_eq_integral_sub` and
`logarithmicEnergy_eq_integral` give `↑(∫Q - L) = ↑(-L) + ↑∫Q` (`EReal.coe_add`, `integral_neg`).

### 3.2 `Equilibrium/LogKernel.lean`

Template: `TauCeti/Analysis/PositiveDefinite/Kernel/Logarithmic.lean`; every proof is the
template's with `|x - y| ↦ ‖z.1 - z.2‖`, `(x - y)^2 ↦ ‖z.1 - z.2‖^2`, `gaussianReal 0 (2 * s) ↦
planarGaussian s`, measurability by `fun_prop` on `ℂ × ℂ`. Differences:

**`planarGaussian`**, instance, **`charFun_planarGaussian`**, **`isOpenPosMeasure_stdGaussian`**,
**`isOpenPosMeasure_planarGaussian`** — proved (`charFun_map_smul`, `charFun_stdGaussian`;
`stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI`,
`(gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure`, pi instance,
`Continuous.isOpenPosMeasure_map`).

**`integral_exp_neg_mul_norm_sq_sub_prod`** — template `integral_exp_neg_mul_sq_sub_prod`. Pointwise:
`(Real.exp (-(s‖z.1-z.2‖²)) : ℂ) = charFun (planarGaussian s) (z.1 - z.2)`
(`charFun_planarGaussian`, `Complex.ofReal_exp`) `= ∫ t, cexp (⟪t, z.1 - z.2⟫ * I) ∂γ_s`
(`charFun_apply`) `= ∫ t, e z t ∂γ_s` with
`e z t := cexp (⟪z.1, t⟫_ℝ * I) * cexp (⟪z.2, -t⟫_ℝ * I)` (`real_inner_comm`, `inner_sub_right`,
`inner_neg_right`, `← Complex.exp_add`, `push_cast; ring`). `Function.uncurry e` is bounded by `1`
and continuous, so integrable on `(μ.prod ν).prod γ_s`; `integral_integral_swap`; for fixed `t`,
`integral_prod_mul` gives `charFun μ t * charFun ν (-t)`, and `charFun_neg` turns the second
factor into `conj (charFun ν t)`.

**`integral_norm_charFun_sub_sq_planarGaussian`** — template verbatim; the swap
`∫ e^{-s‖·‖²}(z.1-z.2) ∂ν.prod μ = … ∂μ.prod ν` is `integral_prod_swap_comp_sub (f := fun t : ℂ => Real.exp (-(s * ‖t‖^2))) (fun t => by rw [norm_neg])`;
integrability `TauCeti.integrable_charFun_mul_conj_charFun _ _ (planarGaussian s)`.

**`integrableOn_and_integral_inv_mul_integral_exp_neg_mul_norm_sq_sub`** — template (private)
`integrableOn_and_integral_inv_mul_integral_exp_neg_mul_sq_sub`, with
`F z s := s⁻¹ * (Real.exp (-(‖z.1-z.2‖^2 * s)) - Real.exp (-(1 * s)))`,
`hsec : 0 < ‖z.1 - z.2‖^2` for `z.1 ≠ z.2` (`pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hz))`),
`hlog_eq : Real.log (1 / ‖z.1-z.2‖^2) = -2 * Real.log ‖z.1-z.2‖` (`one_div`, `Real.log_inv`,
`Real.log_pow`, `push_cast; ring`). Frullani: `Real.integrableOn_inv_mul_exp_neg_mul_sub (hsec) one_pos`,
`Real.integral_Ioi_abs_inv_mul_exp_neg_mul_sub`, `Real.integral_Ioi_inv_mul_exp_neg_mul_sub`;
Fubini `integrable_prod_iff`, `integral_integral_swap`, `Integrable.integral_prod_right`.

**`abs_log_norm_sub_le`** — template (private) `abs_log_abs_sub_le`: lower bound via
`-log ‖a-b‖ = log ((‖a-b‖^2)⁻¹)/2 ≤ log (1 + (‖a-b‖^2)⁻¹)/2`; upper bound via
`‖a - b‖ ≤ (1+‖a‖)(1+‖b‖)` (`TauCeti.one_add_norm_add_le a (-b)`, `sub_eq_add_neg`, `norm_neg`).

**`integrable_log_one_add_norm_of_integrable_log_norm_sub_prod`** — template
`integrable_log_one_add_abs_of_integrable_log_abs_sub_prod`: a Fubini section
`hμ.prod_right_ae.exists` gives `x₀` with `w ↦ log ‖x₀ - w‖` integrable; then
`log (1+‖y‖) ≤ log (1+‖x₀‖) + log 2 + |log ‖x₀ - y‖|` (`TauCeti.one_add_norm_add_le x₀ (y - x₀)`,
`Real.log_one_add_le_abs_log_add_log_two`).

**`integrable_log_one_add_inv_sq_norm_sub`**, **`lintegral_ofReal_log_one_add_inv_sq_norm_sub`**,
**`two_mul_lintegral_ofReal_log_one_add_inv_sq_norm_sub_le`**, **`integrable_log_norm_sub_prod`**,
**`integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq`**, **`integral_log_norm_sub_add_le`**
— templates `integrable_log_one_add_inv_sq_sub` (private), `lintegral_ofReal_log_one_add_inv_sq_sub`
(with `u := ‖z.1 - z.2‖^2`), `two_mul_lintegral_ofReal_log_one_add_inv_sq_sub_le` (private; uses
`integral_norm_charFun_sub_sq_planarGaussian s.toNNReal`, `Real.coe_toNNReal`),
`integrable_log_abs_sub_prod`, the private `integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq`,
`integral_log_abs_sub_add_le`, verbatim modulo the replacements.

**`integral_log_norm_sub_add_eq_iff`** — template `integral_log_abs_sub_add_eq_iff` up to
`hae' : (fun t => ‖charFun μ t - charFun ν t‖^2) =ᵐ[planarGaussian s.toNNReal] 0` for some `s > 0`.
Replace the `gaussianReal_absolutelyContinuous'` step by: `haveI := isOpenPosMeasure_planarGaussian
(hs' : s.toNNReal ≠ 0)` (`Real.toNNReal_pos.2 hs`); `(Continuous.ae_eq_iff_eq _ continuous_charFun continuous_charFun).1
(hae'.mono fun t ht => by simpa [sub_eq_zero] using ht)` gives `charFun μ = charFun ν`; conclude
`Measure.ext_of_charFun` (`ν` finite from `hmass`).

**Combinations** — `integral_log_norm_sub_prod_swap`, `integrable_log_norm_sub_prod_swap_iff`
(proved), `integrable_log_norm_sub_smul_add_smul_prod`, `integral_log_norm_sub_smul_add_smul_prod`:
templates in `TauCeti/Analysis/SpecialFunctions/Integrability/Log.lean` l. 186–240 verbatim
(`Measure.add_prod`, `Measure.prod_add`, `Measure.prod_smul_left/right`, `integral_add_measure`,
`integral_smul_nnreal_measure`).

**`strictConcaveOn_integral_log_norm_sub_prod`** — template verbatim (membership: atomless by the
`NullSingletonClass` instances for `+`, `•` and `measure_singleton`; mass `a m + b m = m`).

### 3.3 `Equilibrium/Existence.lean`

**`integrable_log_norm_sub_restrict_closedBall_prod`** — template
`integrable_log_abs_sub_restrict_Icc_prod`. `g := (closedBall 0 (2*r)).indicator (log ‖·‖)`,
integrable: `(TauCeti.locallyIntegrable_log_norm (μ := volume)).integrableOn_isCompact (isCompact_closedBall 0 (2*r))`
then `.integrable_indicator measurableSet_closedBall`. With `ν := volume.restrict (closedBall 0 r)`:
`hprod := hg.comp_snd ν : Integrable (g ∘ snd) (ν.prod volume)`;
`measurePreserving_prod_sub_swap volume ν : MeasurePreserving (fun z => (z.2, z.1 - z.2)) (volume.prod ν) (ν.prod volume)`
gives `Integrable (fun z => g (z.1 - z.2)) (volume.prod ν)`; `mono_measure`
(`Measure.prod_mono Measure.restrict_le_self le_rfl`); on `closedBall 0 r ×ˢ closedBall 0 r`
(`Measure.prod_restrict`, `ae_restrict_mem`) `‖z.1 - z.2‖ ≤ 2r`, so `g (z.1 - z.2) = log ‖z.1-z.2‖`.

**`exists_weightedEnergy_lt_top`** — template `exists_logarithmicEnergy_lt_top`, simplified:
1. `⋃ n : ℕ, {z | |Q z| ≤ n} = univ`; if `volume (B ∩ {|Q| ≤ n}) = 0` for all `n`, then
   `volume B = 0` (`measure_iUnion_null`, `inter_iUnion`), contradicting `Complex.volume_closedBall`
   (`= ofReal 1 ^ 2 * NNReal.pi ≠ 0`). Fix such `n`, `A := B ∩ {|Q| ≤ n}` (measurable:
   `measurableSet_closedBall.inter (measurableSet_le (hQ.abs) measurable_const)`).
2. `μ := ⟨volume[|A], cond_isProbabilityMeasure_of_finite hvol (measure_ne_top_of_subset …)⟩`;
   `hP : ν₂ = (volume A)⁻¹ • (volume A)⁻¹ • (volume.restrict A).prod (volume.restrict A)`
   (`ProbabilityMeasure.toMeasure_prod`, `ProbabilityMeasure.coe_mk`, `ProbabilityTheory.cond_prod_cond`).
3. `ν₂`-a.e. `z ∈ A ×ˢ A ∧ z.1 ≠ z.2` (`ae_restrict_mem`, `Measure.ae_fst_ne_snd_prod`,
   `Measure.ae_smul_measure`).
4. `weightedEnergy_le_lintegral_sub_add Q μ 0`; a.e. `(k z - 0).toENNReal = ofReal ((Q z.1+Q z.2)/2 - log ‖z.1-z.2‖) ≤ ofReal (n + |log ‖z.1-z.2‖|)`;
   the right side is integrable (`integrable_log_norm_sub_restrict_closedBall_prod 1`, `.abs`,
   `mono_measure` with `restrict_mono inter_subset_left`, `smul_measure` twice with
   `ENNReal.inv_ne_top.2 hvol`), so `∫⁻ < ⊤` (`Integrable.lintegral_lt_top`, `lintegral_mono_ae`);
   `↑(finite) + ↑0 < ⊤`.

**`exists_isMinOn_weightedEnergy`** — template `exists_isMinOn_logarithmicEnergy` verbatim (floor
`a = 2b`, `EReal.exists_between_coe_real`, `LowerSemicontinuousOn.exists_isMinOn` on the compact
sublevel set).

**Support lemmas** — templates in `MinimizerSupport.lean` verbatim:
`mul_mul_lintegral_le_setLIntegral_prod_of_isMinOn` (minimality against `μ[|A]`,
`ProbabilityTheory.cond_isProbabilityMeasure`, `cond_prod_cond`, `Measure.prod_restrict`,
`EReal.addLECancellable_coe`), `ofReal_mul_le_setLIntegral_compl_prod`,
`measure_lt_energyConfinement_eq_zero_of_isMinOn` (the inequality `I ≥ p² I + (1-p²)(M - b)`),
`ae_coe_energyConfinement_add_le_of_isMinOn` (`eventually_le_const_iff_forall_gt_eventually_lt_const`),
`support_subset_of_isMinOn_weightedEnergy` (`Measure.support_subset_of_isClosed`),
`isCompact_support_of_isMinOn_weightedEnergy` (floor `b` from `bddBelow_range_energyConfinement`,
`weightedEnergy_lt_top_of_isMinOn hQ.measurable`). Replace every
`logarithmicEnergy_eq_lintegral_sub_add μ ha` by `weightedEnergy_eq_lintegral_sub_add μ (ae_of_all _ ha)`
and `coe_toReal_logarithmicEnergy h` by `EReal.coe_toReal h (weightedEnergy_ne_bot ha μ)`.

### 3.4 `Equilibrium/Uniqueness.lean`

**`eq_of_isMinOn_weightedEnergy`** — template `eq_of_isMinOn_logarithmicEnergy` verbatim with
`weightedEnergy_eq_integral_sub` (no floor argument), `integrable_log_norm_sub_of_weightedEnergy_ne_top ha`,
`integrable_log_norm_sub_smul_add_smul_prod`, `integrable_log_norm_sub_prod`,
`strictConcaveOn_integral_log_norm_sub_prod 1`, `ProbabilityMeasure.toMeasure_injective`.

**`existsUnique_isMinOn_weightedEnergy`** — template `existsUnique_isMinOn_logarithmicEnergy`:
`hconf := tendsto_energyConfinement hgrowth`, `b` from `bddBelow_range_energyConfinement`,
`exists_isMinOn_weightedEnergy hQ hconf`, uniqueness by `eq_of_isMinOn_weightedEnergy
(coe_two_mul_le_weightedEnergyKernel hb')` with `integrable_of_weightedEnergy_ne_top hQ.measurable hgrowth hb'`.

**`integral_logarithmicPotential`** — `simp only [Measure.logarithmicPotential_def]`;
`(integral_prod _ h).symm`. **`integrable_logarithmicPotential`** — `h.integral_prod_left`.

**`weightedEnergy_le_of_le_potential`** (new; cf. Saff–Totik Thm I.3.3, unchecked).
Floor: `b` from `exists_le_energyConfinement hQ hgrowth`, `ha := coe_two_mul_le_weightedEnergyKernel hb`.
If `weightedEnergy Q ν = ⊤`, `le_top`. Otherwise, with `μ' := μ.toMeasure`, `ν' := ν.toMeasure`:
atomless (`nullSingletonClass_of_weightedEnergy_ne_top`); `Q ∈ L¹(μ'), L¹(ν')`
(`integrable_of_weightedEnergy_ne_top`); pair logs `hμμ, hνν`
(`integrable_log_norm_sub_of_weightedEnergy_ne_top ha`, rewritten by `toMeasure_prod`);
`hμν := integrable_log_norm_sub_prod hμμ hνν`, `hνμ := integrable_log_norm_sub_prod_swap_iff.2 hμν`.
Write `Lαβ := L(α', β')`. Then
* `Eμ : weightedEnergy Q μ = ↑(∫Q dμ' - Lμμ)`, `Eν` likewise (`weightedEnergy_eq_integral_sub`,
  `ae_fst_ne_snd_of_weightedEnergy_ne_top`);
* PD: `Lμμ + Lνν ≤ 2 Lμν` (`integral_log_norm_sub_add_le (by simp) hμμ hνν`, masses `1`);
* `∫ p_μ dν' = Lνμ = Lμν` (`integral_logarithmicPotential hνμ`, `integral_log_norm_sub_prod_swap`),
  `∫ p_μ dμ' = Lμμ`;
* from `hge`: `F ≤ ∫ (Q - 2 p_μ) dν' = ∫Q dν' - 2 Lμν` (`integral_mono (integrable_const F)
  (hQν.sub ((integrable_logarithmicPotential hνμ).const_mul 2)) hge`, `integral_const`,
  `probReal_univ`, `integral_sub`, `integral_const_mul`);
* from `hle`: `∫Q dμ' - 2 Lμμ ≤ F` (`integral_mono_ae … (integrable_const F) hle`);
* so `∫Q dμ' - Lμμ ≤ F + Lμμ ≤ ∫Q dν' - 2Lμν + Lμμ ≤ ∫Q dν' - Lνν`; `EReal.coe_le_coe_iff`, `linarith`.

### 3.5 `Equilibrium/Basic.lean`

All proved except **`exists_droplet_subset_setOf_le`**: `b` floor; `σ := equilibriumMeasure Q`,
`I := weightedEnergy Q σ = ↑c₀` (`EReal.coe_toReal`, `_lt_top`, `_ne_bot`);
`support_subset_of_isMinOn_weightedEnergy` gives `f z + b ≤ c₀` on the droplet;
`(isCompact_droplet hQ hgrowth).isBounded.subset_closedBall 0` gives `R` with `‖z‖ ≤ R`. Then
`Q z = 2 f z + 2 log (1 + ‖z‖) ≤ 2 (c₀ - b) + 2 log (1 + max R 0)` =: `c`
(`Real.log_le_log`, `le_max_left`).

### 3.6 `Equilibrium/Ginibre.lean`

Constants: `dA = (ofReal π)⁻¹ • volume`, `dA B = 1` (proved), `σ := dA.restrict B`
(`Measure.restrict_smul`: `σ = (ofReal π)⁻¹ • volume.restrict B`, so `∫ f ∂σ = π⁻¹ ∫_B f dx dy` by
`integral_smul_measure`, `ENNReal.toReal_inv`, `ENNReal.toReal_ofReal Real.pi_pos.le`).

**`circleAverage_log_norm_sub_eq`.** `(fun w => log ‖z - w‖) = (log ‖· - z‖)` (`norm_sub_rev`);
`circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne'` (root namespace; `c = 0`,
`a = z`) gives `log r + log⁺ (r⁻¹ * ‖0 - z‖)`; `zero_sub`, `norm_neg`. If `‖z‖ ≤ r`:
`|r⁻¹ ‖z‖| ≤ 1`, `Real.posLog_eq_zero_iff`, and `max r ‖z‖ = r`. If `r < ‖z‖`:
`Real.posLog_eq_log`, `Real.log_mul`, `Real.log_inv`, and `max r ‖z‖ = ‖z‖`.

**`integral_mul_log_max`.** *Case `t ≤ 1`:* split at `t`
(`intervalIntegral.integral_add_adjacent_intervals`; integrability: the integrand is continuous,
`r * log (max r t)`: for `t > 0` `max r t ≥ t > 0`; for `t = 0` it equals
`Real.continuous_mul_log` on `r ≥ 0` — simplest: `ContinuousOn.intervalIntegrable` on each piece
after `intervalIntegral.integral_congr`). On `[0, t]`, `max r t = t`:
`∫₀ᵗ r log t = log t · t²/2` (`intervalIntegral.integral_mul_const`, `integral_id`). On `[t, 1]`,
`max r t = r`: `∫ₜ¹ r log r = F 1 - F t`, `F r = r²/2 · log r - r²/4`
(`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht1 hcont hderiv hint`;
`hderiv` on `Ioo t 1` (`r > 0`): `(r²/2 log r)' = r log r + r/2`, `Real.hasDerivAt_log`;
`hcont`: `F r = (r/2) (r log r) - r²/4`, continuous by `Real.continuous_mul_log`).
Total: `t² log t/2 - 1/4 - t² log t/2 + t²/4 = (t² - 1)/4` (`Real.log_one`). *Case `t > 1`:*
`max r t = t` on `[0,1]`, `∫₀¹ r log t = log t / 2`.

**`setIntegral_closedBall_log_norm_sub`.** `B = {w | 0 ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ 1}` (`ext`, `simp`).
`hf : IntegrableOn (log ‖z - ·‖) B` from `(TauCeti.locallyIntegrable_log_norm_sub z).integrableOn_isCompact (isCompact_closedBall 0 1)`.
`TauCeti.integral_annulus_eq_integral_circleMap le_rfl zero_le_one hf`:
`∫_B = ∫ r in 0..1, r • ∫ θ in -π..π, log ‖z - circleMap 0 r θ‖`. By
`TauCeti.circleAverage_eq_integral_neg_pi_pi` the inner integral is
`2π · circleAverage (log ‖z - ·‖) 0 r = 2π log (max r ‖z‖)` for `r ∈ Ioc 0 1`
(`intervalIntegral.integral_congr_ae`, the point `r = 0` is null; or `integral_congr` on `uIoc`).
So `∫_B = 2π ∫₀¹ r log max(r, ‖z‖) = 2π · (integral_mul_log_max (norm_nonneg z))`, which is
`π (‖z‖² - 1)/2` or `π log ‖z‖`.

**`logarithmicPotential_ginibreDisc`** — `Measure.logarithmicPotential_def`, the `σ` constants
above, `setIntegral_closedBall_log_norm_sub`, `π⁻¹ π = 1`.

**`ginibreQ_sub_two_mul_logarithmicPotential`** — unfold `ginibreQ`, rewrite, `split_ifs`;
`ring` and `Real.log_pow` (`log (‖z‖²) = 2 log ‖z‖`).
**`one_le_…`** — inside: `le_rfl`; outside, `t := ‖z‖² > 0`, `Real.log_le_sub_one_of_pos`.

**`integral_ginibreQ_ginibreDisc`** — `∫ ‖z‖² ∂σ = π⁻¹ ∫_B ‖w‖²`; by
`TauCeti.integral_annulus_eq_integral_circleMap` (integrable: continuous on compact,
`ContinuousOn.integrableOn_compact`) and `norm_circleMap_zero`:
`∫_B ‖w‖² = ∫₀¹ r · 2π r² dr = 2π/4` (`integral_pow`); total `1/2`.

**`integrable_log_norm_sub_ginibreDisc`** — `σ.prod σ = c • c • (volume.restrict B).prod (volume.restrict B)`
(`Measure.restrict_smul`, `Measure.prod_smul_left`, `Measure.prod_smul_right`), `c = (ofReal π)⁻¹ ≠ ⊤`;
`((integrable_log_norm_sub_restrict_closedBall_prod 1).smul_measure hc).smul_measure hc`.

**`weightedEnergy_ginibreDisc`** — `weightedEnergy_eq_integral_sub ginibreDisc hQ hlog hne`:
`hQ` (bounded by `1` on `B`: `Integrable.mono' (integrable_const 1)`, `ae_restrict_mem`),
`hlog` the previous lemma (`toMeasure_prod`), `hne` from `Measure.ae_fst_ne_snd_prod`
(`σ` atomless: instance for `c • volume.restrict B`). `L(σ,σ) = ∫ p_σ dσ`
(`integral_logarithmicPotential`) `= ∫ (‖z‖² - 1)/2 dσ` (a.e. on `B`,
`logarithmicPotential_ginibreDisc`, `if_pos`) `= (1/2 - 1)/2 = -1/4`
(`integral_sub`, `integral_div`, `integral_const`, `σ univ = 1`). So `I = 1/2 + 1/4 = 3/4`
(`EReal.coe_eq_coe_iff`, `norm_num`).

**`isMinOn_weightedEnergy_ginibreDisc`** — `isMinOn_weightedEnergy_of_le_potential
(continuous_norm.pow 2).lowerSemicontinuous ginibre_bulkPotential.growth (by rw [weightedEnergy_ginibreDisc]; exact EReal.coe_ne_top _)
(F := 1) one_le_ginibreQ_sub_two_mul_logarithmicPotential hle`, `hle` from `ae_restrict_mem
measurableSet_closedBall` and `ginibreQ_sub_two_mul_logarithmicPotential` (`if_pos`).

**`equilibriumMeasure_ginibreQ`** — `rw [← eq_equilibriumMeasure_of_isMinOn hlsc ginibre_bulkPotential.growth
isMinOn_weightedEnergy_ginibreDisc]; rfl`.

**`support_dA_restrict_closedBall`** — `⊆`: `Measure.support_restrict_subset` and
`isClosed_closedBall.closure_eq`. `⊇`: `haveI : dA.IsOpenPosMeasure := Measure.isOpenPosMeasure_smul _ (by simp [Real.pi_pos])`;
`Measure.support_eq_univ`; `Measure.interior_inter_support` and `interior_closedBall _ one_ne_zero`
give `ball 0 1 ⊆ support`; the support is closed (`Measure.isClosed_support`), so
`closedBall 0 1 = closure (ball 0 1) ⊆ support` (`closure_ball _ one_ne_zero`, `closure_minimal`).

**`weightedEnergy_equilibriumMeasure_ginibreQ`** — `equilibriumMeasure ginibreQ = ginibreDisc`
(`eq_equilibriumMeasure_of_isMinOn …).symm`), `weightedEnergy_ginibreDisc`.

**`ginibreQc_sub_two_mul_logarithmicPotential`** — `equilibriumMeasure_ginibreQ`,
`logarithmicPotential_ginibreDisc`, unfold `ginibreQc`, `split_ifs`; outside:
`1 + log (‖z‖²) - 2 log ‖z‖ = 1` (`Real.log_pow`).

## 4. Lean statements

Generated verbatim from the scaffold (proofs elided as `…`; definitions in full; the line
`open Classical in` before `CS.equilibriumMeasure` is omitted by the extraction). All in
`namespace CS` with `open MeasureTheory Metric Set Filter Topology` (+ `ProbabilityTheory` in
`LogKernel`/`Existence`), `open scoped ENNReal NNReal` (+ `ComplexConjugate`, `Real`).

```lean
-- CountingStatistics/Equilibrium/Energy.lean
/-- The weighted logarithmic kernel `k_Q(z, w) = (Q z + Q w) / 2 + log (1 / |z - w|)` of the
energy `I_Q` (p. 11), as an extended real; it is `+∞` on the diagonal. -/
def weightedEnergyKernel (Q : ℂ → ℝ) (z : ℂ × ℂ) : EReal :=
  ((Q z.1 + Q z.2) / 2 : ℝ) - ENNReal.log (edist z.1 z.2)

@[simp]
theorem weightedEnergyKernel_diag (Q : ℂ → ℝ) (x : ℂ) :
    weightedEnergyKernel Q (x, x) = ⊤ := …

/-- Off the diagonal the kernel is the real number `(Q x + Q y) / 2 - log |x - y|`. -/
theorem weightedEnergyKernel_of_ne (Q : ℂ → ℝ) {x y : ℂ} (h : x ≠ y) :
    weightedEnergyKernel Q (x, y) = (((Q x + Q y) / 2 - Real.log ‖x - y‖ : ℝ) : EReal) := …

theorem weightedEnergyKernel_swap (Q : ℂ → ℝ) (z : ℂ × ℂ) :
    weightedEnergyKernel Q z.swap = weightedEnergyKernel Q z := …

@[simp]
theorem weightedEnergyKernel_ne_bot (Q : ℂ → ℝ) (z : ℂ × ℂ) :
    weightedEnergyKernel Q z ≠ ⊥ := …

/-- A lower semicontinuous potential gives a lower semicontinuous kernel. -/
theorem lowerSemicontinuous_weightedEnergyKernel {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q) :
    LowerSemicontinuous (weightedEnergyKernel Q) := …

/-- A measurable potential gives a measurable kernel. -/
theorem measurable_weightedEnergyKernel {Q : ℂ → ℝ} (hQ : Measurable Q) :
    Measurable (weightedEnergyKernel Q) := …

/-- The confinement term `Q z / 2 - log (1 + |z|)`; the kernel dominates the sum of its values at
the two points (`CS.coe_energyConfinement_add_le_kernel`). -/
def energyConfinement (Q : ℂ → ℝ) (z : ℂ) : ℝ :=
  Q z / 2 - Real.log (1 + ‖z‖)

theorem lowerSemicontinuous_energyConfinement {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q) :
    LowerSemicontinuous (energyConfinement Q) := …

theorem measurable_energyConfinement {Q : ℂ → ℝ} (hQ : Measurable Q) :
    Measurable (energyConfinement Q) := …

/-- `|z - w| ≤ (1 + |z|)(1 + |w|)` gives `k_Q(z, w) ≥ f(z) + f(w)` for the confinement term `f`. -/
theorem coe_energyConfinement_add_le_kernel (Q : ℂ → ℝ) (z : ℂ × ℂ) :
    ((energyConfinement Q z.1 + energyConfinement Q z.2 : ℝ) : EReal) ≤
      weightedEnergyKernel Q z := …

/-- A floor `b` of the confinement term gives the kernel floor `2 b`. -/
theorem coe_two_mul_le_weightedEnergyKernel {Q : ℂ → ℝ} {b : ℝ}
    (hb : ∀ x, b ≤ energyConfinement Q x) (z : ℂ × ℂ) :
    ((2 * b : ℝ) : EReal) ≤ weightedEnergyKernel Q z := …

/-- **Confinement from the growth condition (2).** If `(1 + η) log |z|² ≤ Q z` for `|z| ≥ R`, the
confinement term tends to `+∞` at infinity: it is `≥ η log |z| - log 2` for `|z| ≥ max R 1`. -/
theorem tendsto_energyConfinement {Q : ℂ → ℝ}
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    Tendsto (energyConfinement Q) (cocompact ℂ) atTop := …

/-- A lower semicontinuous confinement term tending to infinity is bounded below. -/
theorem bddBelow_range_energyConfinement {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hconf : Tendsto (energyConfinement Q) (cocompact ℂ) atTop) :
    BddBelow (range (energyConfinement Q)) := …

/-- Under lower semicontinuity and the growth condition (2) the confinement term has a real
floor. -/
theorem exists_le_energyConfinement {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    ∃ b : ℝ, ∀ z, b ≤ energyConfinement Q z := …

/-- The weighted logarithmic energy (p. 11)
`I_Q(μ) = ∬ log (1 / |z - w|) dμ(z) dμ(w) + ∫ Q dμ`, as the extended integral of the kernel
`CS.weightedEnergyKernel Q` against `μ ⊗ μ`: the infimum over real levels `a` of
`∫⁻ (k_Q - a)⁺ d(μ ⊗ μ) + a`.  This is `∫ k_Q` when `k_Q⁺` is integrable (possibly `⊥`), and `⊤`
otherwise.  Under the growth condition (2) the kernel is bounded below and the infimum is attained
at any floor (`CS.weightedEnergy_eq_lintegral_sub_add`). -/
def weightedEnergy (Q : ℂ → ℝ) (μ : ProbabilityMeasure ℂ) : EReal :=
  ⨅ a : ℝ, (((∫⁻ z, (weightedEnergyKernel Q z - a).toENNReal ∂(μ.prod μ).toMeasure : ℝ≥0∞) :
    EReal) + a)

/-- When the kernel is almost surely at least `a`, the energy is the shifted lower integral. -/
theorem weightedEnergy_eq_lintegral_sub_add {Q : ℂ → ℝ} (μ : ProbabilityMeasure ℂ) {a : ℝ}
    (ha : ∀ᵐ z ∂(μ.prod μ).toMeasure, (a : EReal) ≤ weightedEnergyKernel Q z) :
    weightedEnergy Q μ =
      ((∫⁻ z, (weightedEnergyKernel Q z - a).toENNReal ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) +
        a := …

/-- Every level bounds the energy from above. -/
theorem weightedEnergy_le_lintegral_sub_add (Q : ℂ → ℝ) (μ : ProbabilityMeasure ℂ) (a : ℝ) :
    weightedEnergy Q μ ≤
      ((∫⁻ z, (weightedEnergyKernel Q z - a).toENNReal ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) +
        a := …

/-- A kernel floor `a` bounds the energy from below. -/
theorem coe_le_weightedEnergy {Q : ℂ → ℝ} {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ weightedEnergyKernel Q z) (μ : ProbabilityMeasure ℂ) :
    (a : EReal) ≤ weightedEnergy Q μ := …

/-- Under a kernel floor the energy is never `⊥`. -/
theorem weightedEnergy_ne_bot {Q : ℂ → ℝ} {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ weightedEnergyKernel Q z) (μ : ProbabilityMeasure ℂ) :
    weightedEnergy Q μ ≠ ⊥ := …

/-- **Lower semicontinuity.** For a lower semicontinuous `Q` whose kernel has a real floor, the
energy is weakly lower semicontinuous on the probability measures. -/
theorem lowerSemicontinuous_weightedEnergy {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q) {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ weightedEnergyKernel Q z) :
    LowerSemicontinuous (weightedEnergy Q) := …

/-- The confinement moment above a floor `b` is controlled by the energy. -/
theorem lintegral_energyConfinement_le_weightedEnergy {Q : ℂ → ℝ} (hQ : Measurable Q) {b : ℝ}
    (hb : ∀ x, b ≤ energyConfinement Q x) (μ : ProbabilityMeasure ℂ) :
    ((∫⁻ x, ENNReal.ofReal (energyConfinement Q x - b) ∂μ.toMeasure : ℝ≥0∞) : EReal) +
      ((2 * b : ℝ) : EReal) ≤ weightedEnergy Q μ := …

/-- **Tightness (Prokhorov).** The probability measures with confinement moment at most a finite
`B` form a weakly compact set. -/
theorem isCompact_setOf_lintegral_energyConfinement_le {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hconf : Tendsto (energyConfinement Q) (cocompact ℂ) atTop) (b : ℝ) {B : ℝ≥0∞}
    (hB : B ≠ ∞) :
    IsCompact {μ : ProbabilityMeasure ℂ |
      ∫⁻ x, ENNReal.ofReal (energyConfinement Q x - b) ∂(μ : Measure ℂ) ≤ B} := …

/-- The sublevel sets of the energy are weakly compact. -/
theorem isCompact_sublevel_weightedEnergy {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hconf : Tendsto (energyConfinement Q) (cocompact ℂ) atTop) (c : ℝ) :
    IsCompact {μ | weightedEnergy Q μ ≤ (c : EReal)} := …

/-- A probability measure with an atom has infinite energy. -/
theorem weightedEnergy_eq_top_of_atom (Q : ℂ → ℝ) (μ : ProbabilityMeasure ℂ) {x : ℂ}
    (hx : μ.toMeasure {x} ≠ 0) :
    weightedEnergy Q μ = ⊤ := …

theorem nullSingletonClass_of_weightedEnergy_ne_top {Q : ℂ → ℝ} {μ : ProbabilityMeasure ℂ}
    (hμ : weightedEnergy Q μ ≠ ⊤) : NullSingletonClass μ.toMeasure := …

/-- Under a measure of finite energy the diagonal is `μ ⊗ μ`-null. -/
theorem ae_fst_ne_snd_of_weightedEnergy_ne_top {Q : ℂ → ℝ} {μ : ProbabilityMeasure ℂ}
    (hμ : weightedEnergy Q μ ≠ ⊤) : ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ≠ z.2 := …

/-- Off the diagonal the kernel is the real function `(Q z + Q w)/2 - log |z - w|`; when the
diagonal is null this function is a.e. above the floor `a`, and the energy is the lower integral
of its excess over `a`, plus `a`. -/
theorem ae_nonneg_and_weightedEnergy_eq_lintegral_ofReal_add {Q : ℂ → ℝ}
    (μ : ProbabilityMeasure ℂ) {a : ℝ} (ha : ∀ z, (a : EReal) ≤ weightedEnergyKernel Q z)
    (hne : ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ≠ z.2) :
    (0 ≤ᵐ[(μ.prod μ).toMeasure]
        fun z : ℂ × ℂ => (Q z.1 + Q z.2) / 2 - Real.log ‖z.1 - z.2‖ - a) ∧
      weightedEnergy Q μ =
        ((∫⁻ z, ENNReal.ofReal ((Q z.1 + Q z.2) / 2 - Real.log ‖z.1 - z.2‖ - a)
          ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) + (a : EReal) := …

/-- With `Q` and the pair logarithm integrable and the diagonal null, the energy is the real
number `∫ Q dμ - ∬ log |z - w| dμ dμ` (no floor is needed: the kernel is then a.e. equal to an
integrable real function, `MeasureTheory.iInf_coe_lintegral_toENNReal_sub_add_eq_integral`). -/
theorem weightedEnergy_eq_integral_sub {Q : ℂ → ℝ} (μ : ProbabilityMeasure ℂ)
    (hQ : Integrable Q μ.toMeasure)
    (hlog : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ).toMeasure)
    (hne : ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ≠ z.2) :
    weightedEnergy Q μ =
      (((∫ x, Q x ∂μ.toMeasure) -
        ∫ z : ℂ × ℂ, Real.log ‖z.1 - z.2‖ ∂(μ.prod μ).toMeasure : ℝ) : EReal) := …

/-- Finite energy makes the confinement term integrable, when it has a floor. -/
theorem integrable_energyConfinement_of_weightedEnergy_ne_top {Q : ℂ → ℝ} (hQ : Measurable Q)
    {b : ℝ} (hb : ∀ x, b ≤ energyConfinement Q x) {μ : ProbabilityMeasure ℂ}
    (hμ : weightedEnergy Q μ ≠ ⊤) : Integrable (energyConfinement Q) μ.toMeasure := …

/-- Under the growth condition (2), `log (1 + |z|)` is bounded by an affine function of the
confinement term above its floor `b`: `log (1 + |z|) ≤ c (f(z) - b) + M` with `c > 0`. -/
theorem exists_log_one_add_norm_le {Q : ℂ → ℝ}
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {b : ℝ} (hb : ∀ x, b ≤ energyConfinement Q x) :
    ∃ c M : ℝ, 0 < c ∧ ∀ x, Real.log (1 + ‖x‖) ≤ c * (energyConfinement Q x - b) + M := …

/-- **Integrability of the potential.** Under the growth condition (2), every probability
measure of finite energy integrates `Q`. -/
theorem integrable_of_weightedEnergy_ne_top {Q : ℂ → ℝ} (hQ : Measurable Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {b : ℝ} (hb : ∀ x, b ≤ energyConfinement Q x) {μ : ProbabilityMeasure ℂ}
    (hμ : weightedEnergy Q μ ≠ ⊤) : Integrable Q μ.toMeasure := …

/-- A measure of finite energy integrating `Q` has an integrable pair logarithm. -/
theorem integrable_log_norm_sub_of_weightedEnergy_ne_top {Q : ℂ → ℝ} {μ : ProbabilityMeasure ℂ}
    {a : ℝ} (ha : ∀ z, (a : EReal) ≤ weightedEnergyKernel Q z) (hQ : Integrable Q μ.toMeasure)
    (hμ : weightedEnergy Q μ ≠ ⊤) :
    Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ).toMeasure := …

/-- For a continuous `Q` and a compactly supported `μ` of infinite unweighted logarithmic energy,
the weighted energy is infinite too (`Q` is bounded on the support). -/
theorem weightedEnergy_eq_top_of_logarithmicEnergy_eq_top {Q : ℂ → ℝ} (hQ : Continuous Q)
    {μ : ProbabilityMeasure ℂ} (hμ : IsCompact (μ : Measure ℂ).support)
    (htop : μ.logarithmicEnergy = ⊤) : weightedEnergy Q μ = ⊤ := …

/-- **Compatibility with the unweighted energy of Tau Ceti.** For a continuous `Q` and a
compactly supported `μ`, `I_Q(μ) = ∬ log (1 / |z - w|) dμ dμ + ∫ Q dμ` with the first term
`MeasureTheory.ProbabilityMeasure.logarithmicEnergy μ` (in `(-∞, ∞]`): the energy of p. 11. -/
theorem weightedEnergy_eq_logarithmicEnergy_add {Q : ℂ → ℝ} (hQ : Continuous Q)
    {μ : ProbabilityMeasure ℂ} (hμ : IsCompact (μ : Measure ℂ).support) :
    weightedEnergy Q μ = μ.logarithmicEnergy + ((∫ z, Q z ∂(μ : Measure ℂ) : ℝ) : EReal) := …
```

```lean
-- CountingStatistics/Equilibrium/LogKernel.lean
/-- The centred Gaussian measure on `ℂ ≅ ℝ²` with covariance `2s` in each real coordinate:
the image of the standard Gaussian `stdGaussian ℂ` under `x ↦ √(2s) x`.  Its characteristic
function is `e^{-s|t|²}` (`CS.charFun_planarGaussian`). -/
def planarGaussian (s : ℝ≥0) : Measure ℂ :=
  (stdGaussian ℂ).map (fun x => Real.sqrt (2 * s) • x)

instance isProbabilityMeasure_planarGaussian (s : ℝ≥0) :
    IsProbabilityMeasure (planarGaussian s) := …

/-- `φ_{γ_s}(t) = e^{-s|t|²}`. -/
theorem charFun_planarGaussian (s : ℝ≥0) (t : ℂ) :
    charFun (planarGaussian s) t = Complex.exp ((-(s * ‖t‖ ^ 2) : ℝ) : ℂ) := …

/-- The standard Gaussian on `ℂ` charges every nonempty open set. -/
theorem isOpenPosMeasure_stdGaussian : (stdGaussian ℂ).IsOpenPosMeasure := …

/-- For `s ≠ 0` the planar Gaussian charges every nonempty open set. -/
theorem isOpenPosMeasure_planarGaussian {s : ℝ≥0} (hs : s ≠ 0) :
    (planarGaussian s).IsOpenPosMeasure := …

/-- The Gaussian kernel `e^{-s|z - w|²}` integrated against `μ ⊗ ν` is the `γ_s`-average of
`φ_μ · conj φ_ν`. -/
theorem integral_exp_neg_mul_norm_sq_sub_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ≥0) :
    ((∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν : ℝ) : ℂ) =
      ∫ t, charFun μ t * conj (charFun ν t) ∂planarGaussian s := …

/-- **Gaussian kernel energy of `μ - ν`**:
`∫ |φ_μ - φ_ν|² dγ_s = G_s(μ,μ) + G_s(ν,ν) - 2 G_s(μ,ν)`, `G_s(μ,ν) = ∬ e^{-s|z-w|²} dμ dν`. -/
theorem integral_norm_charFun_sub_sq_planarGaussian [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ≥0) :
    ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂planarGaussian s =
      (∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod μ) +
        (∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂ν.prod ν) -
          2 * ∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν := …

/-- The Gaussian kernel is integrable against a finite measure on `ℂ × ℂ`. -/
theorem integrable_exp_neg_mul_norm_sq_sub (α : Measure (ℂ × ℂ)) [IsFiniteMeasure α] {s : ℝ}
    (hs : 0 ≤ s) : Integrable (fun z : ℂ × ℂ => Real.exp (-(s * ‖z.1 - z.2‖ ^ 2))) α := …

/-- The Frullani superposition of the pair logarithm, with its integrability. -/
theorem integrableOn_and_integral_inv_mul_integral_exp_neg_mul_norm_sq_sub
    {α : Measure (ℂ × ℂ)} [IsFiniteMeasure α] (hdiag : ∀ᵐ z ∂α, z.1 ≠ z.2)
    (hlog : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) α) :
    IntegrableOn (fun s => s⁻¹ *
        ((∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂α) - α.real univ * Real.exp (-s))) (Ioi 0) ∧
      ∫ s in Ioi 0, s⁻¹ *
          ((∫ z, Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂α) - α.real univ * Real.exp (-s)) =
        -2 * ∫ z, Real.log ‖z.1 - z.2‖ ∂α := …

/-- `log (1 + t⁻²) ≥ 0`. -/
theorem log_one_add_inv_sq_nonneg (t : ℝ) : 0 ≤ Real.log (1 + (t ^ 2)⁻¹) := …

/-- `|log |a - b|| ≤ log (1 + |a|) + log (1 + |b|) + ½ log (1 + |a - b|⁻²)`. -/
theorem abs_log_norm_sub_le (a b : ℂ) :
    |Real.log ‖a - b‖| ≤
      Real.log (1 + ‖a‖) + Real.log (1 + ‖b‖) + Real.log (1 + (‖a - b‖ ^ 2)⁻¹) / 2 := …

/-- A finite measure with integrable pair logarithm integrates `log (1 + |z|)`. -/
theorem integrable_log_one_add_norm_of_integrable_log_norm_sub_prod [IsFiniteMeasure μ]
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ)) :
    Integrable (fun x : ℂ => Real.log (1 + ‖x‖)) μ := …

/-- The singular term `log (1 + |z - w|⁻²)` is integrable when the pair logarithm is. -/
theorem integrable_log_one_add_inv_sq_norm_sub {α : Measure (ℂ × ℂ)} [IsFiniteMeasure α]
    (hlog : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) α) :
    Integrable (fun z : ℂ × ℂ => Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) α := …

/-- Frullani superposition of the singular term, as lower integrals. -/
theorem lintegral_ofReal_log_one_add_inv_sq_norm_sub {α : Measure (ℂ × ℂ)} [SFinite α]
    (hdiag : ∀ᵐ z ∂α, z.1 ≠ z.2) :
    ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂α =
      ∫⁻ s in Ioi 0, ENNReal.ofReal (s⁻¹ * (1 - Real.exp (-s))) *
        ∫⁻ z, ENNReal.ofReal (Real.exp (-(s * ‖z.1 - z.2‖ ^ 2))) ∂α := …

/-- Superposed positive definiteness of the Gaussian kernels on the singular term. -/
theorem two_mul_lintegral_ofReal_log_one_add_inv_sq_norm_sub_le [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν] :
    2 * ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂μ.prod ν ≤
      ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂μ.prod μ +
        ∫⁻ z, ENNReal.ofReal (Real.log (1 + (‖z.1 - z.2‖ ^ 2)⁻¹)) ∂ν.prod ν := …

/-- **Mixed integrability.** For atomless finite measures with integrable pair logarithms, the
pair logarithm is integrable against `μ ⊗ ν`. -/
theorem integrable_log_norm_sub_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod ν) := …

/-- The weighted Gaussian energies of `μ - ν` are nonnegative, integrable on `(0, ∞)`, and
integrate to twice the logarithmic energy defect. -/
theorem integrableOn_and_integral_inv_mul_integral_norm_charFun_sub_sq [IsFiniteMeasure μ]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    IntegrableOn (fun s => s⁻¹ *
        ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂planarGaussian s.toNNReal) (Ioi 0) ∧
      (∀ s ∈ Ioi (0 : ℝ), 0 ≤ s⁻¹ *
        ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂planarGaussian s.toNNReal) ∧
      ∫ s in Ioi 0, s⁻¹ *
          ∫ t, ‖charFun μ t - charFun ν t‖ ^ 2 ∂planarGaussian s.toNNReal =
        2 * (2 * (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν) -
          (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ) - ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν) := …

/-- **Conditional positive definiteness of `-log |z - w|`.** -/
theorem integral_log_norm_sub_add_le [IsFiniteMeasure μ]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ) + ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν ≤
      2 * ∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν := …

/-- **Conditional strict positive definiteness of `-log |z - w|`**: equality only for `μ = ν`. -/
theorem integral_log_norm_sub_add_eq_iff [IsFiniteMeasure μ]
    [NullSingletonClass μ] [NullSingletonClass ν] (hmass : μ univ = ν univ)
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν)) :
    (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ) + ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν =
      2 * ∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν ↔ μ = ν := …

/-- The pair logarithm has the same integral against `ν ⊗ μ` and `μ ⊗ ν`. -/
theorem integral_log_norm_sub_prod_swap [SFinite μ] [SFinite ν] :
    ∫ z : ℂ × ℂ, Real.log ‖z.1 - z.2‖ ∂ν.prod μ = ∫ z : ℂ × ℂ, Real.log ‖z.1 - z.2‖ ∂μ.prod ν := …

theorem integrable_log_norm_sub_prod_swap_iff [SFinite μ] [SFinite ν] :
    Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod μ) ↔
      Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod ν) := …

/-- Integrability of the pair logarithm against the square of `a • μ + b • ν`. -/
theorem integrable_log_norm_sub_smul_add_smul_prod [SFinite μ] [SFinite ν]
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν))
    (hμν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod ν)) (a b : ℝ≥0) :
    Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖)
      ((a • μ + b • ν).prod (a • μ + b • ν)) := …

/-- The self-energy of `a • μ + b • ν` as a quadratic form. -/
theorem integral_log_norm_sub_smul_add_smul_prod [SFinite μ] [SFinite ν]
    (hμ : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod ν))
    (hμν : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod ν)) (a b : ℝ≥0) :
    ∫ z, Real.log ‖z.1 - z.2‖ ∂(a • μ + b • ν).prod (a • μ + b • ν) =
      a ^ 2 * (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ) +
        2 * a * b * (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν) +
          b ^ 2 * ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν := …

/-- **Strict concavity of the planar logarithmic self-energy** at fixed mass `m`. -/
theorem strictConcaveOn_integral_log_norm_sub_prod (m : ℝ≥0∞) :
    StrictConcaveOn ℝ≥0
      {μ : Measure ℂ | IsFiniteMeasure μ ∧ NullSingletonClass μ ∧ μ univ = m ∧
        Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (μ.prod μ)}
      fun μ => ∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ := …
```

```lean
-- CountingStatistics/Equilibrium/Existence.lean
/-- The pair logarithm is integrable on `closedBall 0 r × closedBall 0 r` for Lebesgue measure. -/
theorem integrable_log_norm_sub_restrict_closedBall_prod (r : ℝ) :
    Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖)
      ((volume.restrict (closedBall (0 : ℂ) r)).prod (volume.restrict (closedBall (0 : ℂ) r))) := …

/-- Every measurable potential admits a probability measure of finite energy. -/
theorem exists_weightedEnergy_lt_top {Q : ℂ → ℝ} (hQ : Measurable Q) :
    ∃ μ : ProbabilityMeasure ℂ, weightedEnergy Q μ < ⊤ := …

/-- A global minimizer of the energy of a measurable potential has finite energy. -/
theorem weightedEnergy_lt_top_of_isMinOn {Q : ℂ → ℝ} (hQ : Measurable Q)
    {μ : ProbabilityMeasure ℂ} (hμ : IsMinOn (weightedEnergy Q) univ μ) :
    weightedEnergy Q μ < ⊤ := …

/-- **Existence of a minimizer.** For a lower semicontinuous potential whose confinement term
tends to infinity, the energy attains a finite minimum over all probability measures on `ℂ`. -/
theorem exists_isMinOn_weightedEnergy {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hconf : Tendsto (energyConfinement Q) (cocompact ℂ) atTop) :
    ∃ μ : ProbabilityMeasure ℂ, IsMinOn (weightedEnergy Q) univ μ ∧ weightedEnergy Q μ < ⊤ := …

/-- Minimality against the conditioning `μ[|A]`: the shifted energy integral of a minimizer over
`A × A` is at least `μ(A)²` times the full shifted energy integral. -/
theorem mul_mul_lintegral_le_setLIntegral_prod_of_isMinOn {Q : ℂ → ℝ} {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ weightedEnergyKernel Q z) {μ : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) univ μ) (A : Set ℂ) :
    μ.toMeasure A * μ.toMeasure A *
        ∫⁻ z, (weightedEnergyKernel Q z - (a : EReal)).toENNReal ∂(μ.prod μ).toMeasure ≤
      ∫⁻ z in A ×ˢ A,
        (weightedEnergyKernel Q z - (a : EReal)).toENNReal ∂(μ.prod μ).toMeasure := …

/-- Off the square of `A = {f ≤ M}` the kernel shifted by `2 b` is at least `M - b`. -/
theorem ofReal_mul_le_setLIntegral_compl_prod {Q : ℂ → ℝ} (hQ : Measurable Q) {b : ℝ}
    (hb : ∀ x, b ≤ energyConfinement Q x) (μ : ProbabilityMeasure ℂ) (M : ℝ) :
    ENNReal.ofReal (M - b) * (1 - μ.toMeasure {x | energyConfinement Q x ≤ M} *
        μ.toMeasure {x | energyConfinement Q x ≤ M}) ≤
      ∫⁻ z in ({x | energyConfinement Q x ≤ M} ×ˢ {x | energyConfinement Q x ≤ M})ᶜ,
        (weightedEnergyKernel Q z - ((2 * b : ℝ) : EReal)).toENNReal ∂(μ.prod μ).toMeasure := …

/-- A minimizer gives no mass to `{f > M}` as soon as its energy is below `M + b`. -/
theorem measure_lt_energyConfinement_eq_zero_of_isMinOn {Q : ℂ → ℝ} (hQ : Measurable Q)
    {b : ℝ} (hb : ∀ x, b ≤ energyConfinement Q x) {μ : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) univ μ) {M : ℝ}
    (hM : weightedEnergy Q μ < ((M + b : ℝ) : EReal)) :
    μ.toMeasure {x | M < energyConfinement Q x} = 0 := …

/-- **Confinement bound for minimizers**: `f(z) + b ≤ I_Q(μ)` for `μ`-almost every `z`. -/
theorem ae_coe_energyConfinement_add_le_of_isMinOn {Q : ℂ → ℝ} (hQ : Measurable Q) {b : ℝ}
    (hb : ∀ x, b ≤ energyConfinement Q x) {μ : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) univ μ) :
    ∀ᵐ x ∂μ.toMeasure, ((energyConfinement Q x + b : ℝ) : EReal) ≤ weightedEnergy Q μ := …

/-- The support of a minimizer lies in the closed sublevel set `{f + b ≤ I_Q(μ)}`. -/
theorem support_subset_of_isMinOn_weightedEnergy {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    {b : ℝ} (hb : ∀ x, b ≤ energyConfinement Q x) {μ : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) univ μ) :
    μ.toMeasure.support ⊆
      {x | ((energyConfinement Q x + b : ℝ) : EReal) ≤ weightedEnergy Q μ} := …

/-- **Minimizers have compact support.** -/
theorem isCompact_support_of_isMinOn_weightedEnergy {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hconf : Tendsto (energyConfinement Q) (cocompact ℂ) atTop) {μ : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) univ μ) :
    IsCompact μ.toMeasure.support := …
```

```lean
-- CountingStatistics/Equilibrium/Uniqueness.lean
/-- **Uniqueness of the minimizer.** If the kernel of `Q` has a real floor, two minimizers of
finite energy under which `Q` is integrable are equal. -/
theorem eq_of_isMinOn_weightedEnergy {Q : ℂ → ℝ} {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ weightedEnergyKernel Q z) {μ ν : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) univ μ) (hν : IsMinOn (weightedEnergy Q) univ ν)
    (hfin : weightedEnergy Q μ ≠ ⊤) (hQμ : Integrable Q μ.toMeasure)
    (hQν : Integrable Q ν.toMeasure) : μ = ν := …

/-- **Existence and uniqueness of the equilibrium measure** (Saff–Totik, Thm I.1.3, with
`Q_ST = Q / 2`).  For a lower semicontinuous `Q` with the growth condition (2), the energy `I_Q`
has exactly one minimizer among the probability measures on `ℂ`. -/
theorem existsUnique_isMinOn_weightedEnergy {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    ∃! μ : ProbabilityMeasure ℂ, IsMinOn (weightedEnergy Q) univ μ := …

/-- The logarithmic potential of `μ` integrated against `ν` is the pair logarithm against
`ν ⊗ μ` (Fubini). -/
theorem integral_logarithmicPotential {μ ν : Measure ℂ} [SFinite μ] [SFinite ν]
    (h : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod μ)) :
    ∫ z, μ.logarithmicPotential z ∂ν = ∫ z : ℂ × ℂ, Real.log ‖z.1 - z.2‖ ∂ν.prod μ := …

theorem integrable_logarithmicPotential {μ ν : Measure ℂ} [SFinite μ]
    (h : Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖) (ν.prod μ)) :
    Integrable μ.logarithmicPotential ν := …

/-- **The energy inequality behind the Frostman criterion.** Let `Q` be lower semicontinuous
with the growth condition (2), and `μ` of finite energy with `F ≤ Q - 2 p_μ` everywhere and
`Q - 2 p_μ ≤ F` `μ`-almost everywhere (`p_μ = μ.logarithmicPotential`, the paper's `-U_μ`).
Then `I_Q(μ) ≤ I_Q(ν)` for every probability measure `ν`. -/
theorem weightedEnergy_le_of_le_potential {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {μ : ProbabilityMeasure ℂ} (hμ : weightedEnergy Q μ ≠ ⊤) {F : ℝ}
    (hge : ∀ z, F ≤ Q z - 2 * (μ : Measure ℂ).logarithmicPotential z)
    (hle : ∀ᵐ z ∂(μ : Measure ℂ), Q z - 2 * (μ : Measure ℂ).logarithmicPotential z ≤ F)
    (ν : ProbabilityMeasure ℂ) :
    weightedEnergy Q μ ≤ weightedEnergy Q ν := …

/-- **Sufficient condition for minimality** (the converse half of Frostman's theorem, cf.
Saff–Totik, Ch. I.3): under the hypotheses of `CS.weightedEnergy_le_of_le_potential`, `μ`
minimizes the energy. -/
theorem isMinOn_weightedEnergy_of_le_potential {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {μ : ProbabilityMeasure ℂ} (hμ : weightedEnergy Q μ ≠ ⊤) {F : ℝ}
    (hge : ∀ z, F ≤ Q z - 2 * (μ : Measure ℂ).logarithmicPotential z)
    (hle : ∀ᵐ z ∂(μ : Measure ℂ), Q z - 2 * (μ : Measure ℂ).logarithmicPotential z ≤ F) :
    IsMinOn (weightedEnergy Q) univ μ := …
```

```lean
-- CountingStatistics/Equilibrium/Basic.lean
/-- The equilibrium measure `σ_Q` (p. 11): the minimizer of the weighted logarithmic energy
`CS.weightedEnergy Q` over the Borel probability measures on `ℂ` (it exists and is unique under
lower semicontinuity and the growth condition (2), `CS.isMinOn_equilibriumMeasure`,
`CS.eq_equilibriumMeasure_of_isMinOn`); the Dirac mass at `0` if there is no minimizer. -/
def equilibriumMeasure (Q : ℂ → ℝ) : ProbabilityMeasure ℂ :=
  if h : ∃ μ : ProbabilityMeasure ℂ, IsMinOn (weightedEnergy Q) univ μ then h.choose
  else diracProba 0

/-- The droplet `S_Q = supp σ_Q` (pp. 3, 11): the support of the equilibrium measure.  It is
compact and nonempty (`CS.isCompact_droplet`, `CS.droplet_nonempty`); its interior is the bulk
`S̊_Q` of Theorem 1.1. -/
def droplet (Q : ℂ → ℝ) : Set ℂ :=
  (equilibriumMeasure Q : Measure ℂ).support

/-- `σ_Q` minimizes the weighted energy. -/
theorem isMinOn_equilibriumMeasure {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    IsMinOn (weightedEnergy Q) univ (equilibriumMeasure Q) := …

/-- **Uniqueness**: every minimizer of the weighted energy is `σ_Q`. -/
theorem eq_equilibriumMeasure_of_isMinOn {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {μ : ProbabilityMeasure ℂ} (hμ : IsMinOn (weightedEnergy Q) univ μ) :
    μ = equilibriumMeasure Q := …

/-- The minimal energy `I_Q(σ_Q)` is finite: `< ⊤` ... -/
theorem weightedEnergy_equilibriumMeasure_lt_top {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    weightedEnergy Q (equilibriumMeasure Q) < ⊤ := …

/-- ... and `≠ ⊥`. -/
theorem weightedEnergy_equilibriumMeasure_ne_bot {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    weightedEnergy Q (equilibriumMeasure Q) ≠ ⊥ := …

/-- The droplet is compact. -/
theorem isCompact_droplet {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    IsCompact (droplet Q) := …

/-- The droplet is nonempty (the support of a probability measure on `ℂ`; no hypothesis on `Q`). -/
theorem droplet_nonempty (Q : ℂ → ℝ) : (droplet Q).Nonempty := …

/-- `σ_Q` is carried by the droplet. -/
theorem equilibriumMeasure_compl_droplet (Q : ℂ → ℝ) :
    (equilibriumMeasure Q : Measure ℂ) (droplet Q)ᶜ = 0 := …

/-- The droplet lies in a sublevel set `{Q ≤ c}` of the potential. -/
theorem exists_droplet_subset_setOf_le {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    ∃ c : ℝ, droplet Q ⊆ {z | Q z ≤ c} := …

/-- `σ_Q` minimizes the energy over the compactly supported probability measures, the class of
p. 11, to which it belongs (`CS.isCompact_droplet`). -/
theorem isMinOn_equilibriumMeasure_compactSupport {Q : ℂ → ℝ} (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    IsMinOn (weightedEnergy Q) {μ : ProbabilityMeasure ℂ | IsCompact (μ : Measure ℂ).support}
      (equilibriumMeasure Q) := …

/-- **Uniqueness in the class of p. 11**: a probability measure minimizing the energy over the
compactly supported probability measures is `σ_Q` (in particular it is compactly supported; the
hypothesis `μ ∈` the class is not needed, since `σ_Q` belongs to it). -/
theorem eq_equilibriumMeasure_of_isMinOn_compactSupport {Q : ℂ → ℝ}
    (hQ : LowerSemicontinuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    {μ : ProbabilityMeasure ℂ}
    (hμ : IsMinOn (weightedEnergy Q) {ν : ProbabilityMeasure ℂ | IsCompact (ν : Measure ℂ).support}
      μ) :
    μ = equilibriumMeasure Q := …

/-- For continuous `Q`, `I_Q(σ_Q) = ∬ log (1 / |z - w|) dσ_Q dσ_Q + ∫ Q dσ_Q`, the first term
being Tau Ceti's `MeasureTheory.ProbabilityMeasure.logarithmicEnergy`. -/
theorem weightedEnergy_equilibriumMeasure_eq_logarithmicEnergy_add {Q : ℂ → ℝ}
    (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    weightedEnergy Q (equilibriumMeasure Q) = (equilibriumMeasure Q).logarithmicEnergy +
      ((∫ z, Q z ∂(equilibriumMeasure Q : Measure ℂ) : ℝ) : EReal) := …
```

```lean
-- CountingStatistics/Equilibrium/Ginibre.lean
/-- `dA(𝔻̄) = 1`. -/
theorem dA_closedBall_zero_one : dA (closedBall (0 : ℂ) 1) = 1 := …

instance isProbabilityMeasure_dA_restrict_closedBall :
    IsProbabilityMeasure (dA.restrict (closedBall (0 : ℂ) 1)) := …

/-- The normalised area measure `𝟙_𝔻 dA` of the closed unit disc, a probability measure. -/
def ginibreDisc : ProbabilityMeasure ℂ :=
  ⟨dA.restrict (closedBall (0 : ℂ) 1), inferInstance⟩

@[simp]
theorem coe_ginibreDisc : (ginibreDisc : Measure ℂ) = dA.restrict (closedBall (0 : ℂ) 1) := …

/-- Circle averages of the logarithmic kernel: `⨍_{|w| = r} log |z - w| = log max(r, |z|)`. -/
theorem circleAverage_log_norm_sub_eq (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Real.circleAverage (fun w => Real.log ‖z - w‖) 0 r = Real.log (max r ‖z‖) := …

/-- `∫₀¹ r log max(r, t) dr = (t² - 1)/4` for `0 ≤ t ≤ 1` and `log t / 2` for `t > 1`. -/
theorem integral_mul_log_max {t : ℝ} (ht : 0 ≤ t) :
    ∫ r in (0 : ℝ)..1, r * Real.log (max r t) =
      if t ≤ 1 then (t ^ 2 - 1) / 4 else Real.log t / 2 := …

/-- `∫_{|w| ≤ 1} log |z - w| dx dy = π (|z|² - 1)/2` for `|z| ≤ 1` and `π log |z|` otherwise. -/
theorem setIntegral_closedBall_log_norm_sub (z : ℂ) :
    ∫ w in closedBall (0 : ℂ) 1, Real.log ‖z - w‖ =
      π * (if ‖z‖ ≤ 1 then (‖z‖ ^ 2 - 1) / 2 else Real.log ‖z‖) := …

/-- **The potential of the disc**: `p_σ(z) = (|z|² - 1)/2` on `𝔻̄` and `log |z|` outside. -/
theorem logarithmicPotential_ginibreDisc (z : ℂ) :
    (dA.restrict (closedBall (0 : ℂ) 1)).logarithmicPotential z =
      if ‖z‖ ≤ 1 then (‖z‖ ^ 2 - 1) / 2 else Real.log ‖z‖ := …

/-- `Q - 2 p_σ = 1` on `𝔻̄` and `|z|² - log |z|²` outside. -/
theorem ginibreQ_sub_two_mul_logarithmicPotential (z : ℂ) :
    ginibreQ z - 2 * (dA.restrict (closedBall (0 : ℂ) 1)).logarithmicPotential z =
      if ‖z‖ ≤ 1 then 1 else ‖z‖ ^ 2 - Real.log (‖z‖ ^ 2) := …

/-- **Frostman inequality for the disc**: `Q - 2 p_σ ≥ 1` everywhere. -/
theorem one_le_ginibreQ_sub_two_mul_logarithmicPotential (z : ℂ) :
    1 ≤ ginibreQ z - 2 * (dA.restrict (closedBall (0 : ℂ) 1)).logarithmicPotential z := …

/-- `∫ |z|² 𝟙_𝔻 dA = 1/2`. -/
theorem integral_ginibreQ_ginibreDisc :
    ∫ z, ginibreQ z ∂(dA.restrict (closedBall (0 : ℂ) 1)) = 1 / 2 := …

/-- The pair logarithm is integrable for `σ ⊗ σ`. -/
theorem integrable_log_norm_sub_ginibreDisc :
    Integrable (fun z : ℂ × ℂ => Real.log ‖z.1 - z.2‖)
      ((dA.restrict (closedBall (0 : ℂ) 1)).prod (dA.restrict (closedBall (0 : ℂ) 1))) := …

/-- `I_Q(σ) = 1/2 + 1/4 = 3/4` for the Ginibre potential. -/
theorem weightedEnergy_ginibreDisc :
    weightedEnergy ginibreQ ginibreDisc = ((3 / 4 : ℝ) : EReal) := …

/-- The disc measure minimizes the Ginibre energy. -/
theorem isMinOn_weightedEnergy_ginibreDisc :
    IsMinOn (weightedEnergy ginibreQ) univ ginibreDisc := …

/-- **The Ginibre equilibrium measure** is `σ = 𝟙_𝔻 dA` (p. 11: `ΔQ 𝟙_{S_Q} dA` with `ΔQ = 1`). -/
theorem equilibriumMeasure_ginibreQ :
    (equilibriumMeasure ginibreQ : Measure ℂ) = dA.restrict (closedBall (0 : ℂ) 1) := …

/-- The support of `𝟙_𝔻 dA` is the closed unit disc. -/
theorem support_dA_restrict_closedBall :
    (dA.restrict (closedBall (0 : ℂ) 1)).support = closedBall 0 1 := …

/-- **The Ginibre droplet** is the closed unit disc. -/
theorem droplet_ginibreQ : droplet ginibreQ = closedBall 0 1 := …

/-- The bulk of the Ginibre droplet is the open unit disc, the set `U` of
`CS.ginibre_bulkPotential`. -/
theorem interior_droplet_ginibreQ : interior (droplet ginibreQ) = ball 0 1 := …

/-- `CS.BulkPotential` holds for the Ginibre potential with `U = interior (droplet ginibreQ)`. -/
theorem ginibre_bulkPotential_droplet :
    BulkPotential ginibreQ ginibreQc (interior (droplet ginibreQ)) := …

/-- The minimal Ginibre energy: `I_Q(σ_Q) = 3/4`. -/
theorem weightedEnergy_equilibriumMeasure_ginibreQ :
    weightedEnergy ginibreQ (equilibriumMeasure ginibreQ) = ((3 / 4 : ℝ) : EReal) := …

/-- `Q̌ + 2 U_Q = c_Q` (p. 11) for the Ginibre potential, with `c_Q = 1` and
`U_Q = -p_{σ_Q}`: `Q̌ - 2 p_{σ_Q} = 1` everywhere. -/
theorem ginibreQc_sub_two_mul_logarithmicPotential (z : ℂ) :
    ginibreQc z - 2 * (equilibriumMeasure ginibreQ : Measure ℂ).logarithmicPotential z = 1 := …
```

## 5. Later target (not scaffolded): Frostman identities and `σ_Q = ΔQ 𝟙_{S_Q} dA`

* **(F1) Euler–Lagrange a.e.** `Q - 2 p_σ = F_Q` `σ_Q`-a.e., `F_Q := ∫ (Q - 2 p_σ) dσ_Q`:
  port of BetaGas `EffectivePotential.lean` (`integral_logarithmicEffectivePotential_le_of_isMinOn`,
  `ae_logarithmicEffectivePotential_eq_of_isMinOn`; mixtures `(1-t)σ + tν` and conditionings).
  ≈ 450 lines.
* **(F2) `Q - 2 p_σ ≥ F_Q` off `S_Q`** (BetaGas `…_le_of_notMem_support`: competitors uniform on small
  discs; `p_σ` is continuous, even harmonic, off `S_Q`). ≈ 300 lines. **Everywhere on `ℂ` (q.e. in
  Saff–Totik)** needs capacity theory (sets of capacity zero are `σ`-null for finite-energy `σ`;
  Tau Ceti's `logarithmicCapacity`) and the lower semicontinuity of `-p_σ`: ≈ 800 lines.
* **(F3) `σ_Q = ΔQ 𝟙_{S_Q} dA` for `C²` `Q`:** from (F1)–(F2) and the distributional Laplacian of the
  potential (Tau Ceti `Measure.integral_laplacian_mul_logarithmicPotential`: `Δ p_μ = 2π μ`), one gets
  `σ = ΔQ dA` on `S̊_Q`; the boundary `∂S_Q` requires `C^{1,1}` regularity of the obstacle problem
  (Q̌ ∈ C^{1,1}, `ΔQ̌ = ΔQ 𝟙_{Q̌=Q}` a.e.): the hard part, ≈ 2500–4000 lines.
* **(F4) `Q̌ + 2U_Q = c_Q`** (link to M15): `Q̌ = F_Q + 2 p_σ` is subharmonic, `≤ Q` by (F2),
  `≤ log |z|² + O(1)`, and maximal (domination principle for potentials, Saff–Totik Thm II.3.2):
  ≈ 1200 lines once M15 defines `Q̌`.

## 6. NOTEBOOK candidates

1. **p. 3 / p. 11, definition of `S_Q` (clarification).** p. 3 says the eigenvalues "accumulate on a
   compact set `S_Q` called the droplet [49]"; p. 11 gives `dσ_Q = ΔQ 𝟙_{S_Q} dA`, which presupposes
   `S_Q`. Neither page states `S_Q := supp σ_Q`. Formalized: `σ_Q` is the minimizer of `I_Q`, and
   `S_Q := supp σ_Q` (Saff–Totik's `S_w`); the formula of p. 11 is then a theorem (proved for
   Ginibre, `equilibriumMeasure_ginibreQ`, `droplet_ginibreQ`).
2. **p. 11, the minimization class (clarification).** `I_Q` is minimized "over all compactly
   supported Borel probability measures". The value of `I_Q` on a measure with `Q ∉ L¹(μ)` or with
   `∬ log⁺|z-w| = ∞` is not specified; for compactly supported `μ` and continuous `Q` it is
   unambiguous in `(-∞, +∞]`. We minimize over all probability measures with `I_Q := ∫ k_Q d(μ⊗μ)`
   (`+∞` when `k_Q⁺` is not integrable), prove the minimizer is compactly supported, and that it is
   also the unique minimizer over the compactly supported class
   (`eq_equilibriumMeasure_of_isMinOn_compactSupport`): the two formulations agree.
3. **p. 11, normalisation vs Saff–Totik (clarification).** `I_Q(μ) = I_w(μ)` for the weight
   `w = e^{-Q/2}` of [49] (`I_w = ∬ log 1/(|z-w| w(z) w(w))`), i.e. `Q_ST = Q/2`. Frostman in [49]:
   `U^σ + Q/2 ≥ F_w` q.e., `≤ F_w` on `S_w`; in the paper's normalisation `2U_Q + Q ≥ c_Q`, with
   `c_Q = 2F_w`. Growth (2) implies the admissibility `|z| w(z) → 0` of [49]. Ginibre: `c_Q = 1`,
   `F_w = 1/2`, `I_Q(σ_Q) = 3/4` (`weightedEnergy_equilibriumMeasure_ginibreQ`).
4. **p. 11, "`𝒩` a set of measure `0` with respect to a certain measure `σ_Q`" (clarification).**
   Read with `σ_Q` the minimizer, the statement is vacuous: `𝒩 := S* \ S_Q` lies outside
   `S_Q = supp σ_Q`, so `σ_Q(𝒩) = 0` always. Its content is with `σ_Q = ΔQ̌ dA = ΔQ 𝟙_{S*} dA`
   (the first formula of p. 11, `S*` the coincidence set): `∫_𝒩 ΔQ dA = 0`, i.e. `ΔQ = 0` a.e. on
   `S* \ S_Q`. Suggest: "where `ΔQ = 0` almost everywhere on `𝒩`".
5. **p. 11, `dσ_Q = ΔQ̌ dA = ΔQ 𝟙_{S_Q} dA` (verification of constants).** With the quarter
   Laplacian (6) and `dA = dx dy/π` the total mass is right: for Ginibre `ΔQ = 1` and
   `∫ 𝟙_𝔻 dA = 1` (`dA_closedBall_zero_one`); in standard notation `σ = (4π)⁻¹ Δ_std Q dx dy` on
   `S_Q`, consistent with `Δ_std log|z| = 2π δ₀`. The second equality needs `Q ∈ C^{1,1}` near
   `S_Q` (the paper's `C²` suffices). Formalized for Ginibre only.
6. **p. 11, `Q̌ + 2U_Q = c_Q` (verification).** Holds on all of `ℂ` for Ginibre with `c_Q = 1`
   (`ginibreQc_sub_two_mul_logarithmicPotential`; `Q̌ = CS.ginibreQc`), confirming `Defs.lean`'s
   `ginibreQc` and the sign/factor conventions.

## 7. Requests

* **R1 (coordinator, M12 `Main.lean`).** Restate the main theorems with the bulk of the actual
  droplet: e.g. `theorem11_droplet (hQ : BulkPotential Q Qc (interior (droplet Q))) …`, a direct
  instance of `theorem11` (no new proof; the theorems hold for every `U`). For `BulkPotential` with
  `U = interior (droplet Q)`, the field `isOpen` is `isOpen_interior`. Ginibre non-vacuity:
  `ginibre_bulkPotential_droplet`. Optionally add to `BulkPotential` (or a new structure) the
  requirement `U = interior (droplet Q)`; this would need `Defs.lean` to define `weightedEnergyKernel`,
  `weightedEnergy`, `equilibriumMeasure`, `droplet` (≈ 25 lines, Mathlib-only: they use only
  `ENNReal.log`, `edist`, `ProbabilityMeasure.prod`, `Measure.support`, `diracProba`; verified: the
  four definitions compile verbatim in a scratch file importing only `Mathlib`).
* **R2 (M15, obstacle).** We use Tau Ceti's `MeasureTheory.Measure.logarithmicPotential` (`p_μ = -U_μ`)
  and define no `CS.logPotential`; M15 should reuse `CS.equilibriumMeasure`, `CS.droplet` and
  `CS.isMinOn_weightedEnergy_of_le_potential`. `ginibreQc_sub_two_mul_logarithmicPotential` is the
  Ginibre case of `Q̌ + 2U_Q = c_Q`; the general identity is target (F4) of §5.
* **R3 (upstream, optional).** The planar proofs are norm-based; generalising `LogKernel`,
  `Energy`, `Existence`, `Uniqueness` to a finite-dimensional real inner product space (with
  `(stdGaussian E).map (√(2s) • ·)`) is mechanical and would subsume Tau Ceti's real-line files.
* **R4 (coordinator, README §3).** Add the row `M16 | Equilibrium.lean (+ Equilibrium/*.lean) |
  weighted energy, σ_Q, S_Q (existence, uniqueness, compact support), Ginibre σ_Q = 𝟙_𝔻 dA |
  M00, M07, Tau Ceti | G14`, and `Equilibrium` to `CountingStatistics.lean` when merged.

## 8. Risks

* EReal bookkeeping (the infimum definition): every BetaGas step that unfolds the single-shift
  definition must go through `weightedEnergy_eq_lintegral_sub_add`; mitigated by the explicit
  substitutions in §3.
* Polar coordinates in `Ginibre.lean` (`integral_annulus_eq_integral_circleMap` needs
  `IntegrableOn` on the annulus form `{0 ≤ ‖w - 0‖ ∧ ‖w - 0‖ ≤ 1}`, and the `r = 0` endpoint in
  `intervalIntegral.integral_congr_ae`); `integral_mul_log_max` at `t = 0` (continuity of
  `r² log r` at `0`, via `Real.continuous_mul_log`).
* `weightedEnergy_eq_logarithmicEnergy_add` (case `⊤`) compares two infima of truncations with a
  shift by `M`; moderate EReal work (≈ 60 lines).
* Build cost: `LogarithmicPotential.Basic` pulls Tau Ceti's distributional Laplacian (already built
  in the shared package during this task).


## Implementation notes

All 66 `sorry`s of `Equilibrium/{Energy,LogKernel,Existence,Uniqueness,Basic,Ginibre}.lean` are
proved (no `sorry`, no `set_option`); the proofs follow the ports described in §3.

* **F1.** The four definitions `weightedEnergyKernel`, `weightedEnergy`, `equilibriumMeasure`,
  `droplet` are in `Equilibrium/Defs.lean` (imports only `CountingStatistics.Defs`, same `open`s,
  `namespace CS`); the body was checked by pasting it before `end CS` of `Defs.lean`.
  `Equilibrium.lean` imports it. F4 (junk values) is in the docstrings.
* **F2.** `Ginibre.lean` uses `TauCeti.circleAverage_log_norm_sub_const_eq_log_max` and
  `TauCeti.integral_mul_log` (modules `Integrals.PosLog`, `Integrals.Log.Power`), following
  `Uniform/Ball/LogarithmicPotential.lean` l. 105-180 with `c = 0`, `r = 1`.  The proof of
  `integral_mul_log_max` is the doc's, with the antiderivative replaced by `TauCeti.integral_mul_log`.
  `circleAverage_log_norm_sub_eq` is kept (3 lines).
* **F3.** Instances `NullSingletonClass dA` and `dA.IsOpenPosMeasure` (via `unfold dA`) in
  `Ginibre.lean`.
* **F5.** `eq_equilibriumMeasure_of_isMinOn_logarithmicEnergy_add` and
  `isMinOn_logarithmicEnergy_add_equilibriumMeasure` at the end of `Basic.lean`.
* **F6.** `weightedEnergy_eq_top_of_logarithmicEnergy_eq_top` now assumes `LowerSemicontinuous Q`
  (min of `Q` on the nonempty compact support via `LowerSemicontinuousOn.exists_isMinOn`).
* **F7.** `integral_sub_le_of_le_potential` (real-number core) in `Uniqueness.lean`;
  `weightedEnergy_le_of_le_potential` is derived from it.
* `integral_log_norm_sub_add_eq_iff`: `IsFiniteMeasure ν` from `hmass` first, as in rv11 §5.
* New helpers: `continuous_log_edist`, `continuous_log_one_add_norm`,
  `eta_log_le_energyConfinement` (Energy); `two_mul_integral_log_norm_sub_sub_sub` (LogKernel;
  `LogKernel.lean` now imports `Energy` for `continuous_log_one_add_norm`);
  `lowerSemicontinuous_ginibreQ` (Ginibre).
* `exists_weightedEnergy_lt_top` is proved inline (no `weightedEnergy_lt_top_of_cond` helper).
* `integrable_of_weightedEnergy_ne_top` does not use the positivity `0 < c` of
  `exists_log_one_add_norm_le`.
* Pitfall: `fun_prop` for measurability of `Function.uncurry F` in the Frullani lemma
  (`integrableOn_and_integral_inv_mul_integral_exp_neg_mul_norm_sq_sub`) timed out when used
  inline; it works on a separate `have hFm : Measurable (Function.uncurry F)`.
