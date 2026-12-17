# M15 — The obstacle function `Q̌` (`CountingStatistics/Obstacle.lean`, `Obstacle/*.lean`)

**Paper pages:** p. 11 (after (17): "`Q̌` denotes the obstacle function (sometimes called the
equilibrium potential), that is, the maximal subharmonic function that satisfies both `Q̌ ≤ Q`
and `Q̌(z) = log|z|² + O(1)` as `|z| → ∞`. The *predroplet* is defined as the coincidence set
`Q̌ = Q`."), p. 14 (the obstacle problem `Q̌_τ = sup{q(z) : q ∈ Subh_τ(ℂ), q ≤ Q}`), p. 2 ((2)),
p. 4 (Ginibre).

**Status:** scaffold. Definitions implemented. Proved already: `IsSubharmonicOn.upperSemicontinuousOn`,
`IsSubharmonicOn.ne_top`, `add_coe_le_coe_iff`, `harmonicOnNhd_log_normSq`, `le_obstacleSup`,
`obstacleSup_le`, `obstacleSup_ne_top`, `obstacleSup_ne_bot`, `coe_obstacle`, `obstacle_le`,
`isSubharmonicOn_obstacle`, `log_sub_le_of_growth`, `bulkPotential_obstacle`, and, modulo
their `sorry` helpers, `isObstacleAdmissible_ginibreQc`, `obstacleSup_ginibreQ_le`,
`obstacle_ginibreQ`, `ginibre_bulkPotential_obstacle`, `ginibre_kernelEstimates_obstacle`. The
other 42 statements are `sorry`. Builds with `scripts/lbuild CountingStatistics.Obstacle` (only
`sorry` warnings). The module is not imported by `CountingStatistics.lean` (see Requests).

**Files**
- `CountingStatistics/Obstacle/Subharmonic.lean` — the notion `CS.IsSubharmonicOn`, criteria,
  the comparison principle, radial examples.
- `CountingStatistics/Obstacle/Basic.lean` — admissible class, `CS.obstacleSup`, `CS.obstacle`,
  `CS.predroplet`, growth, envelope theorem, bridge `CS.bulkPotential_obstacle`.
- `CountingStatistics/Obstacle/Ginibre.lean` — `CS.obstacle_ginibreQ : obstacle ginibreQ =
  ginibreQc`, `CS.predroplet_ginibreQ`, the Ginibre hypotheses with the true `Q̌`.
- `CountingStatistics/Obstacle.lean` — imports the three files (module docstring only).

**Depends on**
- M00 `Defs.lean`: `BulkPotential`, `KernelEstimates`, `qLap`, `ginibreQ`, `ginibreQc`,
  `corrKernel`, `ginibrePoly`.
- M07 `Ginibre.lean`: `ginibreQc_le`, `ginibreQc_le_log_add_one`, `ginibre_bulkPotential`,
  `ginibre_kernelEstimates` (only in `Obstacle/Ginibre.lean`).
- Tau Ceti (`.lake/packages/TauCeti/TauCeti`):
  - `Analysis/InnerProductSpace/Harmonic/Superharmonic.lean`: `TauCeti.IsSuperharmonicOn`
    (fields `lowerSemicontinuousOn`, `ne_bot`, `ballMean_le`, `exists_ne_top`),
    `TauCeti.IsSuperharmonicOn.congr`, `TauCeti.IsSuperharmonicOn.lscRegularization_iInf`
    (the envelope theorem);
  - `MeasureTheory/Integral/Average/Ball.lean` (re-exported): `TauCeti.ballMean`,
    `TauCeti.ballMean_mono`, `ContinuousMap.setAverage_le_ballMean`,
    `ContinuousOn.ballMean_coe_eq_setAverage`;
  - `Topology/Semicontinuity/Regularization.lean` (re-exported): `TauCeti.lscRegularization`,
    `TauCeti.lscRegularization_le`, `LowerSemicontinuousAt.le_lscRegularization`;
  - `Analysis/InnerProductSpace/Harmonic/MeanValue/Basic.lean`:
    `TauCeti.mul_le_setIntegral_ball_of_laplacian_nonneg` (sub-mean value inequality on every
    ball for `C²` functions with `Δ ≥ 0`), `InnerProductSpace.HarmonicOnNhd.setAverage_ball_eq`
    (mean value property on every ball);
  - `Analysis/InnerProductSpace/Laplacian/Basic.lean`: `ContDiffAt.laplacian_comp_norm_sq`
    (Laplacian of a radial function `ρ(|z|²)`).
- Mathlib: `AnalyticAt.harmonicAt_log_norm`, `HarmonicAt.const_smul`, `Real.posLog`,
  `Real.continuous_posLog`, `UpperSemicontinuousOn.exists_isMaxOn`,
  `UpperSemicontinuousWithinAt.add'`, `EReal.continuousAt_add`, `ContinuousMap.exists_restrict_eq`
  (Tietze), `setIntegral_pos_iff_support_of_nonneg_ae`, `frontier_closedBall'`, … (each cited
  below where used; all checked with `#check`).

**Provides**
- `CS.IsSubharmonicOn`, `CS.IsObstacleAdmissible`, `CS.obstacleSup`, `CS.obstacle`,
  `CS.predroplet`.
- `CS.bulkPotential_obstacle` (for whoever wants to replace `Qc` by `obstacle Q` in the main
  theorems: `theorem11 (bulkPotential_obstacle …) hp hE …` with
  `hE : KernelEstimates Q (obstacle Q) U K`).
- `CS.obstacle_ginibreQ`, `CS.ginibre_bulkPotential_obstacle`,
  `CS.ginibre_kernelEstimates_obstacle`, `CS.predroplet_ginibreQ`.
- The toolbox `CS.IsSubharmonicOn.le_of_le_frontier` (maximum principle for `[-∞,∞)`-valued
  upper semicontinuous subharmonic functions), `CS.isSubharmonicOn_of_forall_lt`,
  `CS.isSubharmonicOn_of_contDiffOn`, `CS.isSubharmonicOn_posLog` (useful for M-modules on the
  equilibrium measure / droplet, if any).

## 1. Overview

### 1.1 The notion of subharmonic function and why it is the classical one

`CS.IsSubharmonicOn u Ω := TauCeti.IsSuperharmonicOn (fun z => -u z) Ω` for `u : ℂ → EReal`
(volume measure on `ℂ`). Unfolding Tau Ceti's structure, this says:

1. `u` is upper semicontinuous on `Ω` (`lowerSemicontinuousOn` of `-u`);
2. `u x ≠ ⊤` for `x ∈ Ω` (`ne_bot` of `-u`): values in `[-∞, ∞)`; `-∞` is allowed;
3. for every `x` and `r > 0` with `closedBall x r ⊆ Ω`:
   `ballMean (-u) x r ≤ -u x` (`ballMean_le`), where
   `ballMean s x r = sup {⨍_{B(x,r)} φ : φ ∈ C(ℂ, ℝ), φ ≤ s on closedBall x r}`;
4. every connected component of `Ω` contains a point with `u ≠ -∞` (`exists_ne_top`).

*Item 3 is the area sub-mean-value inequality.* For `u` as in 1–2, `-u` is lower semicontinuous
and `> -∞` on the compact disc `D̄ = closedBall x r`, hence bounded below there and the increasing
limit of continuous functions `φ_n` on `D̄` (Baire's theorem; extend each by Tietze). By monotone
convergence `ballMean (-u) x r = ⨍_{B(x,r)} (-u) ∈ (-∞, ∞]` (Lebesgue integral; the circle is
null), so 3 reads `u(x) ≤ ⨍_{B(x,r)} u dA ∈ [-∞, ∞)` for every closed disc in `Ω`.

*Comparison with the classical definition* (Ransford, *Potential Theory in the Complex Plane*,
§2.2: `u : U → [-∞, ∞)` upper semicontinuous with the *local* circle sub-mean inequality
`u(w) ≤ (2π)⁻¹ ∫ u(w + re^{it}) dt` for `0 < r < ρ(w)`; Armitage–Gardiner, *Classical Potential
Theory*, Def. 3.1.2, add `u ≢ -∞` on components). On an open set `U` the two notions coincide
(up to the `≢ -∞` convention):
- classical ⇒ ours: a classical subharmonic function satisfies the circle sub-mean inequality on
  *every* closed disc in `U` (Ransford §2.4, via the comparison with the Poisson integral), and
  integrating in the radius (polar coordinates) gives the area inequality 3 on every disc;
- ours ⇒ classical: 3 for small discs already gives the maximum principle (the set where an
  upper semicontinuous function with the area sub-mean inequality attains its maximum is open;
  this is exactly `CS.IsSubharmonicOn.eqOn_ball_of_le` below), hence the comparison with the
  Poisson integral of continuous majorants on circles, hence the circle sub-mean inequality on
  every circle (Ransford's proof of the global sub-mean inequality uses only upper semicontinuity
  and the maximum principle).
This equivalence is quoted, not formalized (it is not needed: every theorem below is about
`CS.IsSubharmonicOn`). The convention 4 (excluding `u ≡ -∞`, as Armitage–Gardiner and Tau
Ceti do; Ransford allows it) does not affect the obstacle problem: the admissible class is
nonempty, and `-∞` never changes a supremum.

*Why the global (all discs) form is the right one to use.* Tau Ceti's envelope theorem
(`TauCeti.IsSuperharmonicOn.lscRegularization_iInf`) needs the mean inequality for a family on a
common set of discs; with a local definition the admissible radii would depend on the member of
the family. With the global form, the sub-mean inequality passes to suprema in one line
(`ballMean_mono`), which is how `Q̌` is shown subharmonic and how the concrete admissible
functions are produced (§2.4, §2.10). We never need the bridge "local ⇒ global" (Poisson integral).

*Other libraries checked.* Tau Ceti's `TauCeti.SubharmonicOn` (continuous, local sub-mean) and
its comparison principles are not used (the `C²` route plus the approximation criterion replaces
any local-to-global bridge). Sibling projects under `~/cloud/papers/Lean` contain only
`IsSubharmonicWeight` structures (weights with a Laplacian measure), nothing on `[-∞,∞)`-valued
usc subharmonic functions, `IsSuperharmonicOn` or `lscRegularization`; no `paperlib` library
was found on the machine.

*The admissible class is not restricted to continuous functions*: `s : ℂ → EReal`, upper
semicontinuous, possibly `-∞`. (Tau Ceti's `TauCeti.SubharmonicOn` is for continuous real
functions; it is not used.)

### 1.2 The obstacle function

`CS.IsObstacleAdmissible Q s`: `IsSubharmonicOn s univ`, `∀ z, s z ≤ Q z`, and
`∃ C R, ∀ z, R ≤ ‖z‖ → s z ≤ log ‖z‖² + C` (the one-sided `s(z) ≤ log|z|² + O(1)` as `|z| → ∞`,
as in the class `Subh_1(ℂ)` of p. 14). `CS.obstacleSup Q z = ⨆ s admissible, s z ∈ EReal`,
`CS.obstacle Q z = (obstacleSup Q z).toReal`, `CS.predroplet Q = {z | obstacle Q z = Q z}`.

Hypotheses. Most results need only
- `hQ : Continuous Q`, and
- `hQg : ∃ C R : ℝ, ∀ z, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z` (weaker than (2); derived from
  (2) by `CS.log_sub_le_of_growth`),

which guarantee that the class is nonempty (without some such hypothesis the class can be empty,
e.g. `Q = -|z|²`, and then `obstacleSup = ⊥`, `obstacle = 0`, and `obstacle_le` fails; they are
sufficient, not necessary: for `Q ≡ 0` the class contains constants). `obstacle_growth` needs only `hQ`; `isCompact_predroplet` needs the
strict growth (2) (`η > 0`).

Results (for `Q` continuous with `hQg`):
- `Q̌` is finite (`coe_obstacle`), `log|z|² - C ≤ Q̌ ≤ Q` (`log_sub_le_obstacle`, `obstacle_le`),
  `Q̌(z) ≤ log|z|² + C` for `|z| ≥ 1` (`obstacle_growth`); in fact every admissible `s` satisfies
  `s(z) ≤ log|z|² + m` for `|z| ≥ R` as soon as `Q ≤ log R² + m` on `|w| = R`
  (`IsObstacleAdmissible.le_log_add`; maximum principle on annuli with the `ε log|z|²` trick).
- `Q̌` is admissible (`isObstacleAdmissible_obstacleSup`), hence the **greatest** admissible
  function (`isGreatest_obstacle`), and also the greatest element of the paper's literal class
  with the two-sided `log|z|² + O(1)` (`isGreatest_obstacle_twoSided`); `Q̌` is subharmonic and
  upper semicontinuous.
- The predroplet is closed; under (2) it is compact.
- `bulkPotential_obstacle`: `ContDiff ℝ 2 Q`, (2), `IsOpen U`, `AnalyticOnNhd ℝ Q U`,
  `qLap Q > 0` on `U` ⟹ `BulkPotential Q (obstacle Q) U`.
- Ginibre: `obstacle ginibreQ = ginibreQc`, predroplet `= closedBall 0 1`.

Not done (item 5 of the task): continuity of `Q̌` for continuous `Q`. The classical proof
(Saff–Totik, Thm I.4.7-type arguments, or Hedenmalm–Makarov) needs that `Q̌` is harmonic off the
predroplet (Poisson modification of an upper semicontinuous function on a disc: Poisson integral
of a usc boundary function, its harmonicity, and the comparison principle), then a translation
argument; estimated 400–600 lines of Lean. Not needed for `BulkPotential`. The droplet
`S_Q = supp ΔQ̌` (Riesz measure of `Q̌`) is not defined either (needs the distributional Laplacian
of a subharmonic function as a positive measure).

### 1.3 Route of the main proofs

- **Maximum principle** (`le_of_le_frontier`), for `u` usc subharmonic with values in `[-∞,∞)`
  and `h` harmonic: `u - h` (an `EReal`-valued usc function, `u + ↑(-h)`) attains a maximum
  `M` on the compact `closure Ω`; if `M > 0`, the set `A` where it is attained is compact and
  contained in `Ω`; at a point `z ∈ A` farthest from a fixed point `z₀ ∈ A`, the sub-mean
  inequality on a disc `closedBall z r ⊆ Ω` forces `u - h ≡ M` on `ball z r` (a continuous
  minorant `-M - h + δ·tent` of `-u` would otherwise have mean `> -u(z)`), and `ball z r`
  contains points of `A` farther from `z₀`. Same scheme as Tau Ceti's
  `IsCompact.exists_mem_frontier_isMaxOn_of_le_setAverage_ball` (for continuous functions),
  without any a.e. argument.
- **Growth** (`le_log_add`): on the annulus `R < |w| < R'` compare `s` with the harmonic
  `h_ε = (1+ε) log|w|² - ε log R² + m`; choose `R'` so large that `h_ε ≥ log|w|² + C_s ≥ s` on
  `|w| = R'`; then `s ≤ h_ε` on `R ≤ |w|`; let `ε → 0`.
- **Nonemptiness / lower bound**: `log(|z|² + 1) - C₀` is admissible (smooth, `Δ = 4/(1+|z|²)² ≥ 0`).
- **Envelope**: Tau Ceti's lower envelope theorem applied to `{-s}`; the usc regularization
  `Q̌*` of `Q̌` is subharmonic, `≤ Q` (`Q` continuous) and `≤ log⁺|z|² + C` (a continuous global
  majorant of `Q̌`), so it is admissible and `Q̌* ≤ Q̌ ≤ Q̌*`.
- **Concrete subharmonic functions** without Poisson integrals: `a log(|z|² + δ) + b` is `C^∞` with
  `Δ = 4aδ/(|z|²+δ)² ≥ 0`, so it satisfies the mean inequality on every disc; `a log⁺(|z|²/ρ)` is
  the pointwise supremum of such functions, hence subharmonic by the approximation criterion
  (`isSubharmonicOn_of_forall_lt`); `ginibreQc` is the supremum of its "tangent" minorants
  `a log⁺(e|z|²/a)`, `0 < a ≤ 1`.

### 1.4 Size estimate

| File | Lean lines (proofs) |
|---|---|
| `Obstacle/Subharmonic.lean` | ≈ 450 (comparison principle ≈ 200 of it) |
| `Obstacle/Basic.lean` | ≈ 450 |
| `Obstacle/Ginibre.lean` | ≈ 130 |
| total | ≈ 1000–1400 (the `EReal` bookkeeping of §2.8–2.10 is where it may grow) |

## 2. `Obstacle/Subharmonic.lean`

Notation: `↑t` is the coercion `ℝ → EReal`; `D̄ = closedBall z r`, `D = ball z r`; volume measure.
Useful `EReal` facts: `EReal.neg_lt_neg_iff`, `EReal.neg_le_neg_iff`, `EReal.neg_le`
(`-a ≤ b ↔ -b ≤ a`), `EReal.le_neg` (`a ≤ -b ↔ b ≤ -a`), `EReal.coe_neg`, `EReal.neg_eq_bot_iff`,
`EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.exists_between_coe_real`
(`x < z → ∃ y : ℝ, x < ↑y ∧ ↑y < z`), `EReal.coe_toReal`, `EReal.toReal_coe`,
`EReal.top_add_coe`; for case splits `induction x using EReal.rec`.

### 2.1 `IsSubharmonicOn.upperSemicontinuousOn`, `IsSubharmonicOn.ne_top` (proved)
For `y > u x`: `-y < -u x`, so `∀ᶠ z in 𝓝[Ω] x, -y < -u z` (lsc of `-u`), i.e. `u z < y`.
`ne_top`: `ne_bot` of `-u` and `EReal.neg_eq_bot_iff`.

### 2.2 `isSubharmonicOn_of_contDiffOn`
`f : ℂ → ℝ`, `ContDiffOn ℝ 2 f Ω`, `∀ z ∈ Ω, 0 ≤ Δ f z` ⟹ `IsSubharmonicOn (↑∘f) Ω`.
No openness needed. Fields of `TauCeti.IsSuperharmonicOn (fun z => -↑(f z)) Ω`; first rewrite
`fun z => -(f z : EReal)` as `fun z => ((-f z : ℝ) : EReal)` (`EReal.coe_neg`).
- `lowerSemicontinuousOn`: `(continuous_coe_real_ereal.comp_continuousOn hf.continuousOn.neg)`
  `.lowerSemicontinuousOn` (as in Tau Ceti's `HarmonicOnNhd.isSuperharmonicOn`).
- `ne_bot`: `EReal.coe_ne_bot`.
- `ballMean_le x r hr hsub`: by `ContinuousOn.ballMean_coe_eq_setAverage`
  (`(hf.continuousOn.mono hsub).neg`), the mean is `↑(⨍ y in ball x r, -f y)`
  `= ↑(-⨍ y in ball x r, f y)` (`average_neg`). It suffices `f x ≤ ⨍_{B(x,r)} f`:
  `TauCeti.mul_le_setIntegral_ball_of_laplacian_nonneg (μ := volume)`
  `(hf.mono (ball_subset_closedBall.trans hsub)) (hf.continuousOn.mono hsub)`
  `(fun y hy => hΔ y (hsub (ball_subset_closedBall hy)))` gives
  `volume.real (ball x r) * f x ≤ ∫ y in ball x r, f y`; with
  `hpos : 0 < volume.real (ball x r)` (`ENNReal.toReal_pos (measure_ball_pos volume x hr).ne'
  measure_ball_lt_top.ne`) and `rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos]`
  (exactly the end of Tau Ceti's `ContDiffOn.subharmonicOn_of_laplacian_nonneg`).
- `exists_ne_top x hx`: `⟨x, mem_connectedComponentIn hx, EReal.coe_ne_top _⟩` (after `neg`).
≈ 30 lines.

### 2.3 `isSubharmonicOn_of_forall_lt` (approximation criterion)
Hypotheses: `U` usc on `Ω`, `U x ≠ ⊤`, each component has a point with `U ≠ ⊥`, and
`happrox`: `∀ x ∈ Ω, ∀ b : ℝ, ↑b < U x → ∃ v, IsSubharmonicOn v Ω ∧ (∀ y ∈ Ω, v y ≤ U y) ∧ ↑b < v x`.
- `lowerSemicontinuousOn` of `-U`: dual of 2.1 (for `y < -U x`: `-y > U x`, eventually
  `U z < -y`, i.e. `y < -U z`).
- `ne_bot`: from `htop` (`EReal.neg_eq_bot_iff`). `exists_ne_top`: from `hbot`
  (`-U y = ⊤ ↔ U y = ⊥`, `EReal.neg_eq_top_iff`).
- `ballMean_le x r hr hsub`: by contradiction, `-U x < ballMean (-U) x r`. Take `c : ℝ` with
  `-U x < ↑c < ballMean (-U) x r` (`EReal.exists_between_coe_real`). Then `↑(-c) < U x`
  (`EReal.neg_lt_comm` or `neg_lt_neg_iff` + `EReal.coe_neg`). Apply `happrox x
  (hsub (mem_closedBall_self hr.le)) (-c)`: `v` subharmonic, `v ≤ U` on `Ω`, `↑(-c) < v x`. Then
  `ballMean (-U) x r ≤ ballMean (-v) x r` (`TauCeti.ballMean_mono`: for `y ∈ closedBall x r ⊆ Ω`,
  `-U y ≤ -v y`) `≤ -v x` (`hv.ballMean_le hr hsub`) `< ↑c` — contradiction.
≈ 35 lines.

### 2.4 `isSubharmonicOn_neg_lscRegularization_iInf` (upper envelope theorem)
`F : ι → ℂ → EReal`, `[Nonempty ι]`, each `IsSubharmonicOn (F i) univ`, `hbdd : ∀ x, ∃ c : ℝ,
∀ᶠ y in 𝓝 x, ∀ i, F i y ≤ c`. Apply `TauCeti.IsSuperharmonicOn.lscRegularization_iInf
(F := fun i y => -F i y) (fun i => hF i) isOpen_univ hbdd'` where `hbdd' x _ := ⟨-c, …⟩`
(`F i y ≤ ↑c → ↑(-c) ≤ -F i y`, `EReal.coe_neg`, `EReal.neg_le_neg_iff`). It gives
`IsSuperharmonicOn (lscRegularization fun y => ⨅ i, -F i y) univ`; the goal is
`IsSuperharmonicOn (fun z => -(-lscRegularization … z)) univ`: `.congr` with
`fun z _ => (neg_neg _).symm`. ≈ 12 lines.

### 2.5 `add_coe_le_coe_iff` (proved), `upperSemicontinuousOn_add_coe`
`x + ↑b ≤ ↑c ↔ x ≤ ↑(c - b)` (by `EReal.rec`). `upperSemicontinuousOn_add_coe`: at `x ∈ K`,
`UpperSemicontinuousWithinAt.add' (hu x hx)
((continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt (hg x hx)).upperSemicontinuousWithinAt)
(EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))`
(the second component `↑(g x)` is finite, so addition is continuous at the pair;
`ContinuousWithinAt.upperSemicontinuousWithinAt` exists). ≈ 10 lines.

### 2.6 `setAverage_ball_tent_pos`
`χ q = max 0 (1 - dist q y / ρ)`, `y ∈ ball z r`, `ρ > 0`: `0 < ⨍_{B(z,r)} χ`.
`setAverage_eq`: `⨍ = (volume.real (ball z r))⁻¹ • ∫_{B(z,r)} χ`, the first factor `> 0`.
`∫_{B(z,r)} χ > 0` by `setIntegral_pos_iff_support_of_nonneg_ae` (`χ ≥ 0`: `le_max_left`;
integrable: `χ` continuous (`continuous_const.max (continuous_const.sub
((continuous_id.dist continuous_const).div_const ρ))`), `ContinuousOn.integrableOn_compact
(isCompact_closedBall z r)` then `.mono_set ball_subset_closedBall`), and
`0 < volume (support χ ∩ ball z r)`: `ball y ρ ∩ ball z r ⊆ support χ ∩ ball z r` (on
`ball y ρ`, `1 - dist q y/ρ > 0`), and `ball y ρ ∩ ball z r` is open and contains `y`, so
`IsOpen.measure_pos volume (isOpen_ball.inter isOpen_ball) ⟨y, mem_ball_self hρ, hy⟩` and
`measure_mono`. ≈ 20 lines.

### 2.7 `IsSubharmonicOn.exists_ball_lt`
`u y < ↑(h y + M)`, `V ∈ 𝓝 y`, `h` continuous at `y` ⟹ `∃ δ > 0, ∃ ρ > 0, ∀ q ∈ ball y ρ,
u q < ↑(h q + M - δ)`.
Take `c : ℝ` with `u y < ↑c < ↑(h y + M)` (`EReal.exists_between_coe_real`), `a := h y + M - c > 0`,
`δ := a/3`. (i) `hu.upperSemicontinuousOn y (mem_of_mem_nhds hyV) ↑(c + a/3) (…)`, an event in
`𝓝[V] y = 𝓝 y` (`nhdsWithin_eq_nhds.2 hyV`): `u q < ↑(c + a/3)`. (ii) `hh` gives
`∀ᶠ q in 𝓝 y, h y - a/3 < h q` (`hh.eventually (lt_mem_nhds …)` or
`Metric.continuousAt_iff`). Combine (`Filter.Eventually.and`), extract `ρ` with
`Metric.eventually_nhds_iff_ball`. For `q ∈ ball y ρ`: `c + a/3 = h y + M - 2a/3 < h q + M - a/3`,
so `u q < ↑(h q + M - δ)` (`EReal.coe_lt_coe_iff`, `linarith`). ≈ 25 lines.

### 2.8 `IsSubharmonicOn.eqOn_ball_of_le` (local step of the maximum principle)
Hypotheses: `hu : IsSubharmonicOn u V`, `0 < r`, `closedBall z r ⊆ V`,
`hh : HarmonicOnNhd h (closedBall z r)`, `hle : ∀ y ∈ D̄, u y ≤ ↑(h y + M)`,
`hz : u z = ↑(h z + M)`. Claim: `u y = ↑(h y + M)` for `y ∈ D`.

By contradiction: `y ∈ D` with `u y ≠ ↑(h y + M)`, so `u y < ↑(h y + M)` (`lt_of_le_of_ne`).
1. `V ∈ 𝓝 y` (`D ⊆ D̄ ⊆ V`, `isOpen_ball.mem_nhds`), `h` continuous at `y`
   (`(hh y (ball_subset_closedBall hy)).1.continuousAt`, `HarmonicAt = ContDiffAt ℝ 2 ∧ …`).
   2.7 gives `δ > 0`, `ρ > 0` with `u q < ↑(h q + M - δ)` on `ball y ρ`.
2. Tietze: `h̃ : C(ℂ, ℝ)` with `h̃ = h` on `D̄`: `ContinuousMap.exists_restrict_eq
   isClosed_closedBall ⟨D̄.restrict h, (continuousOn_iff_continuous_restrict.1 hhc)⟩` with
   `hhc : ContinuousOn h D̄` (from `hh`); then `h̃ q = h q` for `q ∈ D̄` by
   `DFunLike.congr_fun heq ⟨q, hq⟩` (as in Tau Ceti's `ContinuousOn.ballMean_coe_eq_setAverage`).
3. Test function `φ : C(ℂ, ℝ)`, `φ q = -M - h̃ q + δ * χ q`, `χ q = max 0 (1 - dist q y / ρ)`
   (continuous; `0 ≤ χ ≤ 1`; `χ q = 0` if `dist q y ≥ ρ`).
   Minorant: `∀ q ∈ D̄, ↑(φ q) ≤ -u q`, i.e. (`EReal.le_neg`, `EReal.coe_neg`)
   `u q ≤ ↑(h q + M - δ χ q)`:
   - `q ∈ ball y ρ`: `u q < ↑(h q + M - δ) ≤ ↑(h q + M - δ χ q)` (`χ q ≤ 1`, `δ > 0`);
   - otherwise `χ q = 0` and `u q ≤ ↑(h q + M)` is `hle`.
4. Means: `↑(⨍_D φ) ≤ ballMean (fun q => -u q) z r` (`ContinuousMap.setAverage_le_ballMean`)
   `≤ -u z` (`hu.ballMean_le hr hzr`) `= ↑(-(h z + M))` (`hz`, `EReal.coe_neg`). And
   `⨍_D φ = -M - h z + δ ⨍_D χ` is the helper `setAverage_ball_test_eq` (2.8a). Hence
   `δ ⨍_D χ ≤ 0`, contradicting `δ > 0` and 2.6. ≈ 45 lines.

**2.8a `setAverage_ball_test_eq`.** For `g, χ : C(ℂ, ℝ)` with `g = h` on `D̄`, `h` harmonic near
`D̄`, `r > 0`: `⨍_D (-M - g + δχ) = -M - h z + δ ⨍_D χ`. Linearity: `setAverage_add`,
`setAverage_sub` (integrability: `(g.continuous.continuousOn.integrableOn_compact
(isCompact_closedBall z r)).mono_set ball_subset_closedBall`, same for `χ`, constants by
`integrableOn_const` with `measure_ball_lt_top.ne`), `average_const_mul`, `setAverage_const
(measure_ball_pos volume z hr).ne' measure_ball_lt_top.ne`; `⨍_D g = ⨍_D h`
(`setAverage_congr_fun measurableSet_ball (ae_of_all _ fun q hq => hg q (ball_subset_closedBall hq))`)
`= h z` (`InnerProductSpace.HarmonicOnNhd.setAverage_ball_eq hh hr`). (Alternatively with
integrals and `HarmonicOnNhd.setIntegral_ball_eq`.) ≈ 20 lines.

### 2.9 `IsSubharmonicOn.exists_le_add_eq`, `IsSubharmonicOn.isClosed_setOf_eq`
`exists_le_add_eq`: `K` compact `⊆ V`, `h` continuous on `K`, `x ∈ K`, `↑(h x) < u x`.
`w q := u q + ↑(-h q)` is usc on `K` (`upperSemicontinuousOn_add_coe
(hu.upperSemicontinuousOn.mono hKV) hh.neg`). `UpperSemicontinuousOn.exists_isMaxOn ⟨x, hx⟩ hK hw` gives `z₀ ∈ K` maximizing `w`.
`w z₀ ≥ w x > 0` (`u x ≠ ⊥`, `≠ ⊤` (`hu.ne_top`), so `u x = ↑t`, `t > h x`). `w z₀ ≠ ⊤`
(`u z₀ ≠ ⊤`, `EReal.add_ne_top`/case split), `w z₀ ≠ ⊥` (`> 0`). Let `M := (w z₀).toReal`;
`↑M = w z₀` (`EReal.coe_toReal`), `M > 0`. For `q ∈ K`: `w q ≤ ↑M` gives
`u q ≤ ↑(M - (-h q)) = ↑(h q + M)` (`add_coe_le_coe_iff`, `ring_nf`). At `z₀`: `u z₀ = ↑(h z₀ + M)`
(write `u z₀ = ↑t` — it is neither `⊥` (else `w z₀ = ⊥`) nor `⊤` — then `t - h z₀ = M`).
≈ 35 lines.

`isClosed_setOf_eq`: `A = {q | q ∈ K ∧ u q = ↑(h q + M)}`. Use `isClosed_iff_clusterPt` or
`closure_subset_iff`: let `q ∈ closure A`. Then `q ∈ K` (`closure_mono` + `hK.closure_eq`). If
`u q ≠ ↑(h q + M)`, then `w q < ↑M` (with `w` as above, by `hle` and `add_coe_le_coe_iff`), so by
usc of `w` within `K`, `∀ᶠ q' in 𝓝[K] q, w q' < ↑M`; but `q ∈ closure A`, `A ⊆ K`, gives
`∃ᶠ q' in 𝓝[K] q, q' ∈ A` (`mem_closure_iff_nhdsWithin_neBot` / `mem_closure_iff_frequently` and
`A ⊆ K`), and on `A`, `w q' = ↑M` — contradiction (`(hfreq.and_eventually hev).exists`).
≈ 25 lines.

### 2.10 `IsSubharmonicOn.le_of_le_frontier` (comparison principle)
`Ω` open bounded, `closure Ω ⊆ V`, `hh : HarmonicOnNhd h (closure Ω)`, `u ≤ h` on `frontier Ω`.
Let `K = closure Ω`, compact (`hΩb.isCompact_closure`); `h` continuous on `K`
(`fun q hq => (hh q hq).1.continuousAt.continuousWithinAt`). Suppose `x ∈ Ω` with `↑(h x) < u x`.
1. 2.9 gives `M > 0`, `u ≤ h + M` on `K`, `z₀ ∈ K` with equality. `A := {q ∈ K | u q = h q + M}`
   is closed (2.9), compact (`hK.of_isClosed_subset`), nonempty (`z₀`).
2. `A ⊆ Ω`: if `q ∈ A \ Ω` then `q ∈ closure Ω \ Ω = frontier Ω` (`hΩ.frontier_eq`), so
   `u q ≤ ↑(h q) < ↑(h q + M)`, contradiction.
3. Farthest point: `hA.exists_isMaxOn hAne (continuous_id.dist continuous_const).continuousOn`
   gives `z ∈ A` with `dist q z₀ ≤ dist z z₀` for `q ∈ A`.
4. `z ∈ Ω` open: `r > 0` with `closedBall z r ⊆ Ω` (`nhds_basis_closedBall.mem_iff.1
   (hΩ.mem_nhds hz)`). Apply 2.8 with `hzr : closedBall z r ⊆ V` (via `subset_closure`, `hΩV`),
   `hh.mono` (`closedBall z r ⊆ Ω ⊆ K`), `hle` from 1 (on `closedBall z r ⊆ K`), and
   `u z = ↑(h z + M)` (`z ∈ A`): `ball z r ⊆ A`.
5. As in Tau Ceti's `exists_mem_frontier_isMaxOn_of_le_setAverage_ball`: `z ∈ sphere z₀ d`,
   `d = dist z z₀`, `= frontier (closedBall z₀ d)ᶜ` (`frontier_compl`, `frontier_closedBall'`), so
   `Metric.mem_closure_iff.1 (frontier_subset_closure hfr) r hr` gives `y ∉ closedBall z₀ d` with
   `dist z y < r`; then `y ∈ ball z r ⊆ A` and `dist y z₀ > d`, contradicting 3.
Conclude `u x ≤ ↑(h x)` (`not_lt`). ≈ 45 lines.

### 2.11 `harmonicOnNhd_log_normSq` (proved)
`log ‖w‖² = 2 log ‖id w‖` (`Real.log_pow`), `AnalyticAt.harmonicAt_log_norm analyticAt_id hz`,
`HarmonicAt.const_smul`.

### 2.12 `laplacian_log_normSq_add`
`ρ t := a * Real.log (t + δ) + b`; the function is `fun w => ρ (‖w‖ ^ 2)` (definitional; use
`show`). `ContDiffAt.laplacian_comp_norm_sq` (needs `ContDiffAt ℝ 2 ρ (‖z‖²)`: `t + δ > 0`,
`((contDiffAt_id.add contDiffAt_const).log hne).const_smul`/`contDiffAt_const.mul …` then
`.add contDiffAt_const`, or `Real.contDiffAt_log.2 hne` composed) gives
`Δ = 4 ‖z‖² ρ''(‖z‖²) + 2 · finrank ℝ ℂ · ρ'(‖z‖²)`, `Complex.finrank_real_complex`.
Derivatives: for `t > -δ`, `HasDerivAt ρ (a * (t + δ)⁻¹) t` (`((hasDerivAt_id t).add_const δ).log
hne |>.const_mul a |>.add_const b`; `HasDerivAt.log` gives `1 / (t + δ)`). So
`deriv ρ =ᶠ[𝓝 t₀] fun t => a * (t + δ)⁻¹` (on the open set `Ioi (-δ)`), and
`deriv (deriv ρ) t₀ = -a / (t₀ + δ)²` (`Filter.EventuallyEq.deriv_eq`, `HasDerivAt.inv`). With
`t₀ = ‖z‖²`: `Δ = -4 a t₀/(t₀+δ)² + 4a/(t₀+δ) = 4aδ/(t₀+δ)²` (`field_simp`, `ring`). ≈ 30 lines.

### 2.13 `isSubharmonicOn_log_normSq_add`
2.2 with `Ω = univ`: `ContDiff ℝ 2` (`((contDiff_norm_sq ℝ).add contDiff_const).log (fun w =>
(by positivity : ‖w‖^2 + δ ≠ 0))`, `contDiff_const.mul`, `.add contDiff_const`, `.contDiffOn`),
and `Δ = 4aδ/(‖z‖²+δ)² ≥ 0` (2.12, `positivity` with `ha`). ≈ 10 lines.

### 2.14 `log_add_sub_log_add_le_posLog`
`a ≥ 0`, `t ≥ 0`, `ρ, δ > 0`: `a log(t+δ) - a log(ρ+δ) ≤ a log⁺(t/ρ)`. Factor `a`
(`mul_le_mul_of_nonneg_left`, `mul_sub`). Case `t ≤ ρ`: `log(t+δ) ≤ log(ρ+δ)` (`Real.log_le_log`),
so the left side is `≤ 0 ≤ log⁺` (`Real.posLog_nonneg`). Case `t > ρ`:
`log(t+δ) - log(ρ+δ) = log((t+δ)/(ρ+δ))` (`Real.log_div`) `≤ log(t/ρ)` (`Real.log_le_log`;
`(t+δ)/(ρ+δ) ≤ t/ρ ⟺ ρ(t+δ) ≤ t(ρ+δ) ⟺ ρδ ≤ tδ`, `div_le_div_iff₀`) `≤ log⁺(t/ρ)`
(`Real.posLog` is `max 0 (log ·)`: `le_max_right`; `Real.posLog_def`). ≈ 20 lines.

### 2.15 `exists_lt_log_add_sub_log_add`
`g δ := a log(t+δ) - a log(ρ+δ)` is continuous at `0` (`t, ρ > 0`; `Real.continuousAt_log`,
`fun_prop`) with `g 0 = a log t - a log ρ = a log(t/ρ)` (`Real.log_div`). So
`∀ᶠ δ in 𝓝 0, b < g δ` (`Filter.Tendsto.eventually_const_lt hb (hcont.tendsto)`, after rewriting
`g 0`); restrict to `𝓝[>] 0` (`nhdsWithin_le_nhds`) and intersect with `self_mem_nhdsWithin`
(`Ioi 0`); `.exists` (`𝓝[>] 0` is `NeBot`). ≈ 15 lines.

### 2.16 `isSubharmonicOn_posLog`
`U z = ↑(a log⁺(‖z‖²/ρ))`, `a ≥ 0`, `ρ > 0`. Criterion 2.3 with `Ω = univ`:
- usc: continuous (`Real.continuous_posLog.comp ((continuous_norm.pow 2).div_const ρ)`,
  `continuous_const.mul`, `continuous_coe_real_ereal.comp`), `Continuous.upperSemicontinuous`
  `.upperSemicontinuousOn`;
- `htop`, `hbot`: real values (`EReal.coe_ne_top`, `⟨x, mem_connectedComponentIn _, EReal.coe_ne_bot _⟩`);
- `happrox x _ b hb`. Case `U x = 0` (i.e. `a = 0` or `‖x‖² ≤ ρ`): `v = fun z => ↑(0 *
  log(‖z‖² + 1) + 0)` (2.13 with `a = 0`, `δ = 1`), `v = 0 ≤ U` (`mul_nonneg ha
  Real.posLog_nonneg`), `↑b < 0 = v x`. Case `U x ≠ 0`: then `a > 0` and `t := ‖x‖² > ρ`
  (`Real.posLog_eq_zero_iff`: `log⁺ y = 0 ↔ |y| ≤ 1`), so `U x = ↑(a log(t/ρ))`
  (`Real.posLog_eq_log`, `1 ≤ |t/ρ|`). 2.15 gives `δ > 0` with `b < a log(t+δ) - a log(ρ+δ)`;
  take `v = fun z => ↑(a log(‖z‖²+δ) + (-(a log(ρ+δ))))`: subharmonic by 2.13, `v ≤ U` by 2.14
  (`t = ‖z‖²`), `↑b < v x`.
≈ 40 lines.

## 3. `Obstacle/Basic.lean`

`hQg` always denotes `∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z`.

### 3.1 Definitions (implemented)
`IsObstacleAdmissible`, `obstacleSup` (`⨆ (s : ℂ → EReal) (_ : IsObstacleAdmissible Q s), s z`),
`obstacle` (`toReal`), `predroplet`. Proved: `le_obstacleSup` (`le_iSup₂`), `obstacleSup_le`
(`iSup₂_le`), `obstacleSup_ne_top`.

### 3.2 `closure_annulus_subset`, `frontier_annulus_subset`
`closure_minimal` with the closed set `{R ≤ ‖w‖} ∩ {‖w‖ ≤ R'}` (`(isClosed_le continuous_const
continuous_norm).inter (isClosed_le continuous_norm continuous_const)`). Frontier: the annulus
is open (`(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm
continuous_const)`), `IsOpen.frontier_eq : frontier s = closure s \ s`; a point of
`closure \ annulus` has `R ≤ ‖w‖ ≤ R'` and not `R < ‖w‖ < R'`, so `‖w‖ = R ∨ ‖w‖ = R'`
(`lt_or_eq_of_le`, `not_and_or`). ≈ 15 lines.

### 3.3 `IsObstacleAdmissible.le_log_add_mul` (the `ε`-step)
Data: `R > 0`, `hm : ‖w‖ = R → Q w ≤ log R² + m`, `ε > 0`, `‖z‖ > R`. From `hs.growth`:
`C, R₀` with `s w ≤ ↑(log‖w‖² + C)` for `‖w‖ ≥ R₀`.
Choose `R'` by the helper `exists_radius_le_mul_log_sub hR hε ‖z‖ R₀ (C - m)`:
`R' > ‖z‖ > R > 0`, `R' ≥ R₀`, `C - m ≤ ε (log R'² - log R²)`.
*Helper* `exists_radius_le_mul_log_sub`: `R' := max (max (r₀ + 1) R₀) (R * Real.exp (c / (2 * ε)))`
(`> 0`); `log R'² - log R² = 2 (log R' - log R)` (`Real.log_pow`) and
`log R' ≥ log (R e^{c/(2ε)}) = log R + c/(2ε)` (`Real.log_le_log`, `Real.log_mul`,
`Real.log_exp`), so `ε (log R'² - log R²) ≥ c`. ≈ 15 lines.
`Ω := {w | R < ‖w‖ ∧ ‖w‖ < R'}`: open, bounded (`⊆ ball 0 R'`, `Metric.isBounded_ball.subset`),
`closure Ω ⊆ {R ≤ ‖w‖ ≤ R'} ⊆ {0}ᶜ` (3.2; `R > 0`), `V = univ`.
`h w := (1 + ε) * Real.log (‖w‖ ^ 2) - ε * Real.log (R ^ 2) + m`, harmonic on `{0}ᶜ ⊇ closure Ω`:
`(harmonicOnNhd_log_normSq w hw).const_smul (c := 1 + ε)` plus constants
(`HarmonicAt.add`, `HarmonicAt.sub`, `harmonicAt_const`; rewrite `h` as
`(1+ε) • log‖·‖² + fun _ => (m - ε log R²)` with `funext; ring`).
Boundary (3.2): `‖w‖ = R`: `s w ≤ ↑(Q w) ≤ ↑(log R² + m) = ↑(h w)` (`(1+ε)L - εL + m = L + m`).
`‖w‖ = R'`: `s w ≤ ↑(log R'² + C)` and `log R'² + C ≤ h w ⟺ C - m ≤ ε(log R'² - log R²)` ✓.
`IsSubharmonicOn.le_of_le_frontier hs.isSubharmonicOn hΩ hΩb (subset_univ _) hh hfr z ⟨hz, _⟩`.
≈ 55 lines (split off the choice of `R'` if longer).

### 3.4 `IsObstacleAdmissible.le_log_add`
If `‖z‖ = R`: `s z ≤ ↑(Q z) ≤ ↑(log R² + m)` and `R = ‖z‖`. If `‖z‖ > R`: let
`A = log‖z‖² + m`, `L = log‖z‖² - log R² ≥ 0`; by 3.3, `s z ≤ ↑(A + ε L)` for all `ε > 0`
(`ring` identity `(1+ε) log‖z‖² - ε log R² + m = A + εL`). If `s z = ⊥` done; `s z ≠ ⊤`
(`hs.isSubharmonicOn.ne_top (mem_univ z)`); so `s z = ↑t` and `t ≤ A + εL ∀ ε > 0`, hence
`t ≤ A` (`le_of_forall_pos_lt_add`-style: if `t > A` take `ε = (t - A)/(2(L+1))`; or
`ge_of_tendsto` along `𝓝[>] 0`). ≈ 25 lines.

### 3.5 `exists_forall_isObstacleAdmissible_le`
`(isCompact_sphere 0 1).exists_isMaxOn (NormedSpace.sphere_nonempty.2 zero_le_one)
hQ.continuousOn` gives `w₀`; `C := Q w₀`. For `‖w‖ = 1`: `Q w ≤ Q w₀ = Real.log (1 ^ 2) + C`
(`one_pow`, `Real.log_one`). Apply 3.4 with `R = 1`. ≈ 10 lines.

### 3.6 `exists_obstacleSup_le_posLog`
`C₁` from 3.5; `M₀ := Q w₁` with `w₁` maximizing `Q` on `closedBall 0 1`
(`(isCompact_closedBall 0 1).exists_isMaxOn`); `C := max C₁ M₀`. `iSup₂_le fun s hs => …`:
`‖z‖ ≥ 1`: `s z ≤ ↑(log‖z‖² + C₁)`, `log‖z‖² = log⁺‖z‖²` (`Real.posLog_eq_log`, `1 ≤ |‖z‖²|`).
`‖z‖ < 1`: `s z ≤ ↑(Q z) ≤ ↑M₀ ≤ ↑(log⁺‖z‖² + C)` (`Real.posLog_nonneg`). ≈ 20 lines.

### 3.7 `exists_isObstacleAdmissible_log`
From `hQg`: `C, R`. `R₁ := max R 1`. `w₁` minimizing `Q` on `closedBall 0 R₁`
(`IsCompact.exists_isMinOn`, nonempty: `0`). `C₀ := max (C + Real.log 2)
(Real.log (R₁ ^ 2 + 1) - Q w₁)`.
- subharmonic: `isSubharmonicOn_log_normSq_add zero_le_one (-C₀) one_pos`, after
  `funext z; congr 1; ring` (`1 * log(‖z‖²+1) + -C₀ = log(‖z‖²+1) - C₀`).
- `≤ Q`: if `‖z‖ ≥ R₁`: `‖z‖² ≥ 1` so `log(‖z‖²+1) ≤ log 2 + log‖z‖²` (helper
  `log_add_one_le_log_two_add`: `t + 1 ≤ 2t`, `Real.log_le_log`, `Real.log_mul`), `log‖z‖² ≤ Q z + C` (`hQg`, `‖z‖ ≥ R`), so
  `log(‖z‖²+1) - C₀ ≤ Q z`. If `‖z‖ < R₁`: `log(‖z‖²+1) ≤ log(R₁²+1)` (`pow_le_pow_left₀`),
  `Q z ≥ Q w₁`.
- growth: `C := Real.log 2 - C₀`, `R := 1`, the same inequality `log(‖z‖²+1) ≤ log 2 + log‖z‖²`.
≈ 40 lines.

### 3.8 `obstacleSup_ne_bot`, `coe_obstacle`, `obstacle_le` (proved)

### 3.9 `log_sub_le_obstacle`
`C := C₀` of 3.7: `↑(log(‖z‖²+1) - C₀) ≤ obstacleSup Q z = ↑(obstacle Q z)` (`le_obstacleSup`,
`coe_obstacle`), and `log‖z‖² ≤ log(‖z‖²+1)` (if `z = 0`: `Real.log_zero`, `log 1 = 0`; else
`Real.log_le_log`). ≈ 12 lines.

### 3.10 `obstacle_growth` (junk-safe, only `hQ`)
`C₁` from 3.5, `C := max C₁ 0`. `obstacleSup Q z ≤ ↑(log‖z‖² + C₁)` (`iSup₂_le`). If
`obstacleSup Q z = ⊥`: `obstacle Q z = 0 ≤ log‖z‖² + C` (`Real.log_nonneg`, `‖z‖² ≥ 1`). Else
`EReal.toReal_le_toReal h hne (EReal.coe_ne_top _)`, `EReal.toReal_coe`. ≈ 15 lines.

### 3.11 `isObstacleAdmissible_neg_lscRegularization` (envelope)
`ι := {s // IsObstacleAdmissible Q s}`, nonempty by 3.7; `G z := -lscRegularization
(fun y => ⨅ i : ι, -i.val y) z`.
- Subharmonic: 2.4 with `F i = i.val`, `hbdd x`: `c := Q x + 1`; `∀ᶠ y in 𝓝 x, Q y < Q x + 1`
  (`hQ.continuousAt.eventually (gt_mem_nhds (lt_add_one _))`), so `i.val y ≤ ↑(Q y) ≤ ↑c`.
- `G ≤ Q`: `G z ≤ ↑(Q z) ⟸ ↑(-Q z) ≤ lscRegularization (…) z` (`EReal.neg_le`, `EReal.coe_neg`)
  `⟸ LowerSemicontinuousAt.le_lscRegularization` with `u y := ↑(-Q y)` (continuous:
  `(continuous_coe_real_ereal.comp hQ.neg).lowerSemicontinuous.lowerSemicontinuousAt`) and
  `Filter.Eventually.of_forall fun y => le_iInf fun i => …` (`i.val y ≤ ↑(Q y) ⟹
  ↑(-Q y) ≤ -i.val y`).
- Growth: `C` from 3.6. The same argument with `u y := ↑(-(log⁺‖y‖² + C))` (continuous) and
  `i.val y ≤ obstacleSup Q y ≤ ↑(log⁺‖y‖² + C)` gives `G z ≤ ↑(log⁺‖z‖² + C)` for all `z`; for
  `‖z‖ ≥ 1`, `log⁺‖z‖² = log‖z‖²` (`Real.posLog_eq_log`). So `growth := ⟨C, 1, …⟩`.
≈ 40 lines.

### 3.12 `obstacleSup_eq_neg_lscRegularization`, `isObstacleAdmissible_obstacleSup`
`≥`: `G z ≤ obstacleSup Q z` (`le_obstacleSup` with 3.11). `≤`: `iSup₂_le fun s hs => …`:
`s z ≤ G z ⟸ lscRegularization (…) z ≤ -s z` (`EReal.le_neg`) and
`TauCeti.lscRegularization_le _ z : lscReg … z ≤ ⨅ i, -i.val z ≤ -s z` (`iInf_le _ ⟨s, hs⟩`).
Then `isObstacleAdmissible_obstacleSup`: `funext` of the equality and 3.11. ≈ 15 lines.

### 3.13 `isGreatest_obstacle`, `isGreatest_obstacle_twoSided`
`isGreatest_obstacle`: `(fun z => ↑(obstacle Q z)) = obstacleSup Q` (`funext (coe_obstacle …)`);
membership by 3.12; upper bound: `fun s hs z => (le_obstacleSup hs z).trans_eq
(coe_obstacle …).symm` (`mem_upperBounds`, `Pi.le_def`).
`twoSided`: membership: subharmonic and `≤ Q` from `isGreatest_obstacle`; the two-sided bound
with `C := max C₁ C₂` (`C₁` from 3.9, `C₂` from 3.10), `R := 1`, `EReal.coe_le_coe_iff`.
Upper bound: a member `s` is `IsObstacleAdmissible` (keep the upper half of the bound), then
`isGreatest_obstacle.2`. ≈ 25 lines.

### 3.14 `isSubharmonicOn_obstacle` (proved), `upperSemicontinuous_obstacle`
usc of `↑∘obstacle Q` on `univ` (2.1, `upperSemicontinuousOn_univ_iff`); for `y > obstacle Q z`:
`↑y > ↑(obstacle Q z)`, eventually `↑(obstacle Q z') < ↑y`, `EReal.coe_lt_coe_iff`. ≈ 10 lines.

### 3.15 `isClosed_predroplet`
`predroplet Q = (fun z => Q z - obstacle Q z) ⁻¹' Iic 0` (`obstacle = Q ⟺ Q - obstacle ≤ 0`,
using `obstacle_le`). `LowerSemicontinuous` of `Q - Q̌`: `hQ.lowerSemicontinuous.add
(upperSemicontinuous_obstacle hQ hQg).neg` (`UpperSemicontinuous.neg`, `sub_eq_add_neg`), then
`LowerSemicontinuous.isClosed_preimage _ 0`. ≈ 12 lines.

### 3.16 `isCompact_predroplet`
`hQg := log_sub_le_of_growth hgrowth`; closed by 3.15. Bounded: `η, R` from (2), `C` from 3.10.
For `z ∈ predroplet` with `‖z‖ ≥ max R 1`: `(1+η) log‖z‖² ≤ Q z = obstacle Q z ≤ log‖z‖² + C`,
so `log‖z‖² ≤ C/η`, `‖z‖ ≤ ‖z‖² ≤ exp(C/η)` (`Real.log_le_iff_le_exp`, `‖z‖ ≥ 1`). So
`predroplet Q ⊆ closedBall 0 (max (max R 1) (Real.exp (C/η)))`;
`Metric.isCompact_of_isClosed_isBounded` with `isBounded_closedBall.subset`. ≈ 25 lines.

### 3.17 `log_sub_le_of_growth`, `bulkPotential_obstacle` (proved)

## 4. `Obstacle/Ginibre.lean`

### 4.1 `ginibreQc_eq_min`, `continuous_ginibreQc`, `ginibreQc_nonneg`
`‖z‖ ≤ 1`: `max 1 ‖z‖² = 1` (`pow_le_one₀`), `log 1 = 0`, `min ‖z‖² 1 = ‖z‖²`. `‖z‖ > 1`:
`max = ‖z‖²`, `1 + log‖z‖² ≤ ‖z‖²` (`Real.log_le_sub_one_of_pos`), `min = 1 + log‖z‖²`.
Continuity from the `min` form: `(continuous_norm.pow 2).min (continuous_const.add
((continuous_const.max (continuous_norm.pow 2)).log fun z => (one_pos.trans_le (le_max_left _ _)).ne'))`.
Nonneg: `‖z‖² ≥ 0`, resp. `log‖z‖² > 0`. ≈ 25 lines.

### 4.2 `mul_posLog_le_ginibreQc`
`0 < a ≤ 1`, `t = ‖w‖²`, `x := t/(a/e) = e t/a`. If `x ≤ 1`: `log⁺ x = 0`
(`Real.posLog_eq_zero_iff`, `x ≥ 0`), `0 ≤ ginibreQc` (4.1). Else `t > 0` and
`log⁺ x = log x = 1 + log t - log a` (`Real.posLog_eq_log`, `Real.log_div`, `Real.log_mul`,
`Real.log_exp`). If `‖w‖ ≤ 1`: `ginibreQc w = t` and `a(1 + log(t/a)) ≤ a·(t/a) = t`
(`Real.log_le_sub_one_of_pos` at `t/a`). If `‖w‖ > 1`: `ginibreQc w = 1 + log t`, `log t > 0`;
`a(1 + log t - log a) ≤ 1 + log t` because `(1 - a) log t ≥ 0` and `a - a log a ≤ 1`
(`Real.log_le_sub_one_of_pos` at `1/a`: `-log a ≤ 1/a - 1`, times `a > 0`). `nlinarith`
with these facts. ≈ 30 lines.

### 4.3 `mul_posLog_eq_ginibreQc`
`w = 0`: both sides `0` (`min 0 1 = 0`, `ginibreQc 0 = 0`; `simp [ginibreQc]`). Else `t = ‖w‖² > 0`. `‖w‖ ≤ 1`: `min t 1 = t`, `t/(t/e) = e`, `log⁺ e = log e = 1`
(`Real.posLog_eq_log`, `1 ≤ |e|` from `Real.add_one_le_exp`), value `t = ginibreQc w`.
`‖w‖ > 1`: `min t 1 = 1`, `t/(1/e) = e t ≥ 1`, `log⁺ = 1 + log t = ginibreQc w`. ≈ 15 lines.

### 4.4 `isSubharmonicOn_ginibreQc`
Criterion 2.3 on `univ`: usc (4.1, continuous), finite values. `happrox x _ b hb`: if `x = 0`,
`ginibreQc 0 = 0`; `v = 0` as in 2.16 (`v ≤ ginibreQc` by 4.1); the split is needed because `isSubharmonicOn_posLog`
requires `ρ = a/e > 0`. If `x ≠ 0`: `a := min ‖x‖² 1 ∈
(0, 1]`, `v z := ↑(a log⁺(‖z‖²/(a/e)))`, subharmonic by `isSubharmonicOn_posLog a.le
(div_pos ha (Real.exp_pos 1))`, `v ≤ ginibreQc` (4.2), `v x = ginibreQc x > b` (4.3). ≈ 25 lines.

### 4.5 `isObstacleAdmissible_ginibreQc`, `obstacleSup_ginibreQ_le`, `obstacle_ginibreQ` (proved,
modulo 4.4)
`≤`: in the disc `s ≤ Q = ginibreQc`; outside, 3.4 with `R = 1`, `m = 1` (`ginibreQ w = 1 =
log 1 + 1` on `‖w‖ = 1`). `≥`: `le_obstacleSup isObstacleAdmissible_ginibreQc`.

### 4.6 `predroplet_ginibreQ`
`obstacle ginibreQ = ginibreQc`; for `‖z‖ ≤ 1`, `ginibreQc z = ‖z‖²`; for `‖z‖ > 1`,
`1 + log‖z‖² < ‖z‖²` (`Real.log_lt_sub_one_of_pos`, `‖z‖² ≠ 1`). `mem_closedBall`,
`dist_zero_right`. ≈ 12 lines.

### 4.7 `ginibre_bulkPotential_obstacle`, `ginibre_kernelEstimates_obstacle` (proved)
`obstacle_ginibreQ ▸ ginibre_bulkPotential`, `obstacle_ginibreQ ▸ ginibre_kernelEstimates`.

## 5. Lean statements (verbatim from the files; proofs omitted)


### `CountingStatistics/Obstacle/Subharmonic.lean`

```lean
/-- A function `u : ℂ → [-∞, ∞]` is **subharmonic** on `Ω` if `-u` is superharmonic in the sense
of Tau Ceti: `u` is upper semicontinuous on `Ω`, `u < +∞` on `Ω`, `u x` is at most the mean of `u`
over every closed disc `closedBall x r ⊆ Ω` (`r > 0`), and `u` is not identically `-∞` on any
connected component of `Ω`.  The mean is `TauCeti.ballMean`, the supremum of the averages of
continuous minorants of `-u` (for `u` upper semicontinuous, `-ballMean (-u)` is the Lebesgue mean
`⨍_{B(x,r)} u ∈ [-∞, ∞)`). -/
def IsSubharmonicOn (u : ℂ → EReal) (Ω : Set ℂ) : Prop :=
  TauCeti.IsSuperharmonicOn (fun z => -u z) Ω

/-- A subharmonic function is upper semicontinuous. -/
theorem IsSubharmonicOn.upperSemicontinuousOn {u : ℂ → EReal} {Ω : Set ℂ}
    (hu : IsSubharmonicOn u Ω) : UpperSemicontinuousOn u Ω

/-- A subharmonic function does not take the value `+∞`. -/
theorem IsSubharmonicOn.ne_top {u : ℂ → EReal} {Ω : Set ℂ} (hu : IsSubharmonicOn u Ω) {x : ℂ}
    (hx : x ∈ Ω) : u x ≠ ⊤

/-- **`C²` functions with nonnegative Laplacian are subharmonic** (on every disc, by
`TauCeti.mul_le_setIntegral_ball_of_laplacian_nonneg`). -/
theorem isSubharmonicOn_of_contDiffOn {f : ℂ → ℝ} {Ω : Set ℂ} (hf : ContDiffOn ℝ 2 f Ω)
    (hΔ : ∀ z ∈ Ω, 0 ≤ Δ f z) : IsSubharmonicOn (fun z => (f z : EReal)) Ω

/-- **Pointwise approximation criterion.** Let `U` be upper semicontinuous on `Ω`, `< +∞`, and
not identically `-∞` on any component.  If for every `x ∈ Ω` and every real `b < U x` there is a
subharmonic `v ≤ U` on `Ω` with `b < v x`, then `U` is subharmonic on `Ω`. -/
theorem isSubharmonicOn_of_forall_lt {U : ℂ → EReal} {Ω : Set ℂ}
    (hU : UpperSemicontinuousOn U Ω) (htop : ∀ x ∈ Ω, U x ≠ ⊤)
    (hbot : ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, U y ≠ ⊥)
    (happrox : ∀ x ∈ Ω, ∀ b : ℝ, (b : EReal) < U x →
      ∃ v : ℂ → EReal, IsSubharmonicOn v Ω ∧ (∀ y ∈ Ω, v y ≤ U y) ∧ (b : EReal) < v x) :
    IsSubharmonicOn U Ω

/-- **Upper envelope theorem.** The upper semicontinuous regularization
`-(lsc-regularization of -sup F)` of the supremum of a nonempty family of subharmonic functions
on `ℂ`, locally uniformly bounded above, is subharmonic (Tau Ceti's
`TauCeti.IsSuperharmonicOn.lscRegularization_iInf` applied to `-F i`). -/
theorem isSubharmonicOn_neg_lscRegularization_iInf {ι : Type*} [Nonempty ι] {F : ι → ℂ → EReal}
    (hF : ∀ i, IsSubharmonicOn (F i) univ)
    (hbdd : ∀ x : ℂ, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, ∀ i, F i y ≤ c) :
    IsSubharmonicOn (fun z => -TauCeti.lscRegularization (fun y => ⨅ i, -F i y) z) univ

/-- `x + b ≤ c` in `EReal` for real `b`, `c` iff `x ≤ c - b`. -/
theorem add_coe_le_coe_iff {x : EReal} {b c : ℝ} :
    x + (b : EReal) ≤ (c : EReal) ↔ x ≤ ((c - b : ℝ) : EReal)

/-- The sum of an upper semicontinuous `EReal` function and a continuous real function is upper
semicontinuous. -/
theorem upperSemicontinuousOn_add_coe {u : ℂ → EReal} {g : ℂ → ℝ} {K : Set ℂ}
    (hu : UpperSemicontinuousOn u K) (hg : ContinuousOn g K) :
    UpperSemicontinuousOn (fun z => u z + (g z : EReal)) K

/-- The tent function `max 0 (1 - dist q y / ρ)` has positive mean over a disc containing `y`. -/
theorem setAverage_ball_tent_pos {z y : ℂ} {r ρ : ℝ} (hy : y ∈ ball z r) (hρ : 0 < ρ) :
    0 < ⨍ q in ball z r, max 0 (1 - dist q y / ρ)

/-- Strict inequality near a point: if `u y < h y + M`, with `h` continuous at `y` and `V` a
neighbourhood of `y`, then `u < h + M - δ` on a disc `ball y ρ`. -/
theorem IsSubharmonicOn.exists_ball_lt {u : ℂ → EReal} {V : Set ℂ} {h : ℂ → ℝ}
    (hu : IsSubharmonicOn u V) {y : ℂ} (hyV : V ∈ 𝓝 y) (hh : ContinuousAt h y) {M : ℝ}
    (hy : u y < ((h y + M : ℝ) : EReal)) :
    ∃ δ > 0, ∃ ρ > 0, ∀ q ∈ ball y ρ, u q < ((h q + M - δ : ℝ) : EReal)

/-- The mean of the test function `-M - g + δ χ` of the local step, for `g` continuous, equal on
the closed disc to a function `h` harmonic there (mean value property). -/
theorem setAverage_ball_test_eq {h : ℂ → ℝ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : HarmonicOnNhd h (closedBall z r)) (g χ : C(ℂ, ℝ)) (hg : ∀ q ∈ closedBall z r, g q = h q)
    (M δ : ℝ) :
    ⨍ q in ball z r, (-M - g q + δ * χ q) = -M - h z + δ * ⨍ q in ball z r, χ q

/-- **Local step of the maximum principle.** If `u` is subharmonic, `h` harmonic near the closed
disc `closedBall z r ⊆ V`, `u ≤ h + M` on the disc and `u z = h z + M`, then `u = h + M` on the
open disc. -/
theorem IsSubharmonicOn.eqOn_ball_of_le {u : ℂ → EReal} {V : Set ℂ} {h : ℂ → ℝ}
    (hu : IsSubharmonicOn u V) {z : ℂ} {r M : ℝ} (hr : 0 < r) (hzr : closedBall z r ⊆ V)
    (hh : HarmonicOnNhd h (closedBall z r))
    (hle : ∀ y ∈ closedBall z r, u y ≤ ((h y + M : ℝ) : EReal))
    (hz : u z = ((h z + M : ℝ) : EReal)) :
    ∀ y ∈ ball z r, u y = ((h y + M : ℝ) : EReal)

/-- If `u > h` somewhere on the compact set `K`, then `u - h` attains a positive finite maximum
`M` on `K`. -/
theorem IsSubharmonicOn.exists_le_add_eq {u : ℂ → EReal} {V K : Set ℂ} {h : ℂ → ℝ}
    (hu : IsSubharmonicOn u V) (hK : IsCompact K) (hKV : K ⊆ V) (hh : ContinuousOn h K)
    {x : ℂ} (hx : x ∈ K) (hux : (h x : EReal) < u x) :
    ∃ M : ℝ, 0 < M ∧ (∀ q ∈ K, u q ≤ ((h q + M : ℝ) : EReal)) ∧
      ∃ z₀ ∈ K, u z₀ = ((h z₀ + M : ℝ) : EReal)

/-- The set where `u - h` attains its maximum `M` over the closed set `K` is closed. -/
theorem IsSubharmonicOn.isClosed_setOf_eq {u : ℂ → EReal} {V K : Set ℂ} {h : ℂ → ℝ}
    (hu : IsSubharmonicOn u V) (hK : IsClosed K) (hKV : K ⊆ V) (hh : ContinuousOn h K) (M : ℝ)
    (hle : ∀ q ∈ K, u q ≤ ((h q + M : ℝ) : EReal)) :
    IsClosed {q | q ∈ K ∧ u q = ((h q + M : ℝ) : EReal)}

/-- **Comparison principle** (maximum principle for `u - h`).  Let `Ω` be a bounded open set,
`u` subharmonic on a set `V ⊇ closure Ω` and `h` harmonic on a neighbourhood of `closure Ω`.  If
`u ≤ h` on `frontier Ω`, then `u ≤ h` on `Ω`. -/
theorem IsSubharmonicOn.le_of_le_frontier {u : ℂ → EReal} {V Ω : Set ℂ} {h : ℂ → ℝ}
    (hu : IsSubharmonicOn u V) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩV : closure Ω ⊆ V) (hh : HarmonicOnNhd h (closure Ω))
    (hle : ∀ z ∈ frontier Ω, u z ≤ (h z : EReal)) :
    ∀ z ∈ Ω, u z ≤ (h z : EReal)

/-- `log |z|²` is harmonic on `ℂ \ {0}`. -/
theorem harmonicOnNhd_log_normSq : HarmonicOnNhd (fun z : ℂ => Real.log (‖z‖ ^ 2)) {0}ᶜ

/-- `Δ (a log(|z|² + δ) + b) = 4 a δ / (|z|² + δ)²` (Mathlib's Laplacian; `δ > 0`). -/
theorem laplacian_log_normSq_add (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    Δ (fun w : ℂ => a * Real.log (‖w‖ ^ 2 + δ) + b) z = 4 * a * δ / (‖z‖ ^ 2 + δ) ^ 2

/-- `a log(|z|² + δ) + b` is subharmonic on `ℂ` for `a ≥ 0`, `δ > 0`. -/
theorem isSubharmonicOn_log_normSq_add {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsSubharmonicOn (fun z => ((a * Real.log (‖z‖ ^ 2 + δ) + b : ℝ) : EReal)) univ

/-- `a log(t + δ) - a log(ρ + δ) ≤ a log⁺(t/ρ)` for `t ≥ 0`, `a ≥ 0`, `ρ, δ > 0`. -/
theorem log_add_sub_log_add_le_posLog {a t ρ δ : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hρ : 0 < ρ)
    (hδ : 0 < δ) :
    a * Real.log (t + δ) - a * Real.log (ρ + δ) ≤ a * Real.posLog (t / ρ)

/-- `a log(t + δ) - a log(ρ + δ) → a log(t/ρ)` as `δ → 0⁺`: some `δ > 0` beats any `b` below
the limit. -/
theorem exists_lt_log_add_sub_log_add {a t ρ b : ℝ} (ht : 0 < t) (hρ : 0 < ρ)
    (hb : b < a * Real.log (t / ρ)) :
    ∃ δ > 0, b < a * Real.log (t + δ) - a * Real.log (ρ + δ)

/-- `a log⁺(|z|²/ρ)` is subharmonic on `ℂ` for `a ≥ 0`, `ρ > 0`: it is the supremum of the
smooth subharmonic functions `a log(|z|² + δ) - a log(ρ + δ)` and `0`. -/
theorem isSubharmonicOn_posLog {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) :
    IsSubharmonicOn (fun z => ((a * Real.posLog (‖z‖ ^ 2 / ρ) : ℝ) : EReal)) univ

```


### `CountingStatistics/Obstacle/Basic.lean`

```lean
/-- The admissible class of the obstacle problem (p. 11): `s` is subharmonic on `ℂ`, `s ≤ Q`, and
`s(z) ≤ log|z|² + O(1)` as `|z| → ∞`. -/
structure IsObstacleAdmissible (Q : ℂ → ℝ) (s : ℂ → EReal) : Prop where
  isSubharmonicOn : IsSubharmonicOn s univ
  le : ∀ z, s z ≤ ((Q z : ℝ) : EReal)
  growth : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → s z ≤ ((Real.log (‖z‖ ^ 2) + C : ℝ) : EReal)

/-- The upper envelope `sup {s z : s admissible}` of the admissible class, in `EReal` (`⊥` if
the class is empty). -/
noncomputable def obstacleSup (Q : ℂ → ℝ) (z : ℂ) : EReal :=
  ⨆ (s : ℂ → EReal) (_ : IsObstacleAdmissible Q s), s z

/-- The obstacle function `Q̌` (p. 11): the upper envelope of the admissible class.  It is finite
when `Q` is continuous with `Q(z) ≥ log|z|² - C` near `∞` (`CS.coe_obstacle`); otherwise the
junk value is `0` (empty class) . -/
noncomputable def obstacle (Q : ℂ → ℝ) (z : ℂ) : ℝ :=
  (obstacleSup Q z).toReal

/-- The predroplet (p. 11): the coincidence set `{Q̌ = Q}`. -/
def predroplet (Q : ℂ → ℝ) : Set ℂ :=
  {z | obstacle Q z = Q z}

/-- Every admissible function lies below the envelope. -/
theorem le_obstacleSup {Q : ℂ → ℝ} {s : ℂ → EReal} (hs : IsObstacleAdmissible Q s) (z : ℂ) :
    s z ≤ obstacleSup Q z

/-- The envelope lies below `Q`. -/
theorem obstacleSup_le (Q : ℂ → ℝ) (z : ℂ) : obstacleSup Q z ≤ ((Q z : ℝ) : EReal)

/-- The envelope is never `+∞`. -/
theorem obstacleSup_ne_top (Q : ℂ → ℝ) (z : ℂ) : obstacleSup Q z ≠ ⊤

/-- The closure of the annulus `{R < |w| < R'}` lies in `{R ≤ |w| ≤ R'}`. -/
theorem closure_annulus_subset (R R' : ℝ) :
    closure {w : ℂ | R < ‖w‖ ∧ ‖w‖ < R'} ⊆ {w : ℂ | R ≤ ‖w‖ ∧ ‖w‖ ≤ R'}

/-- The frontier of the annulus `{R < |w| < R'}` lies on the two circles. -/
theorem frontier_annulus_subset (R R' : ℝ) :
    frontier {w : ℂ | R < ‖w‖ ∧ ‖w‖ < R'} ⊆ {w : ℂ | ‖w‖ = R ∨ ‖w‖ = R'}

/-- The choice of the outer radius in the `ε`-step: `R' > r₀`, `R' ≥ R₀` and
`c ≤ ε (log R'² - log R²)`. -/
theorem exists_radius_le_mul_log_sub {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (r₀ R₀ c : ℝ) :
    ∃ R' : ℝ, r₀ < R' ∧ R₀ ≤ R' ∧ c ≤ ε * (Real.log (R' ^ 2) - Real.log (R ^ 2))

/-- The `ε`-step of the growth estimate: for `ε > 0` and `|z| > R`,
`s(z) ≤ (1 + ε) log|z|² - ε log R² + m` (comparison principle on an annulus `R < |w| < R'`
with `R'` large). -/
theorem IsObstacleAdmissible.le_log_add_mul {Q : ℂ → ℝ} {s : ℂ → EReal}
    (hs : IsObstacleAdmissible Q s) {R m : ℝ} (hR : 0 < R)
    (hm : ∀ w : ℂ, ‖w‖ = R → Q w ≤ Real.log (R ^ 2) + m) {ε : ℝ} (hε : 0 < ε) {z : ℂ}
    (hz : R < ‖z‖) :
    s z ≤ (((1 + ε) * Real.log (‖z‖ ^ 2) - ε * Real.log (R ^ 2) + m : ℝ) : EReal)

/-- **Uniform growth of admissible functions.** If `Q ≤ log R² + m` on the circle `|w| = R`
(`R > 0`), every admissible `s` satisfies `s(z) ≤ log|z|² + m` for `|z| ≥ R`. -/
theorem IsObstacleAdmissible.le_log_add {Q : ℂ → ℝ} {s : ℂ → EReal}
    (hs : IsObstacleAdmissible Q s) {R m : ℝ} (hR : 0 < R)
    (hm : ∀ w : ℂ, ‖w‖ = R → Q w ≤ Real.log (R ^ 2) + m) {z : ℂ} (hz : R ≤ ‖z‖) :
    s z ≤ ((Real.log (‖z‖ ^ 2) + m : ℝ) : EReal)

/-- The uniform constant: for continuous `Q`, every admissible `s` satisfies
`s(z) ≤ log|z|² + C` for `|z| ≥ 1`, with `C = max_{|w|=1} Q`. -/
theorem exists_forall_isObstacleAdmissible_le {Q : ℂ → ℝ} (hQ : Continuous Q) :
    ∃ C : ℝ, ∀ s : ℂ → EReal, IsObstacleAdmissible Q s →
      ∀ z : ℂ, 1 ≤ ‖z‖ → s z ≤ ((Real.log (‖z‖ ^ 2) + C : ℝ) : EReal)

/-- A global continuous majorant of the envelope: `Q̌(z) ≤ log⁺|z|² + C`. -/
theorem exists_obstacleSup_le_posLog {Q : ℂ → ℝ} (hQ : Continuous Q) :
    ∃ C : ℝ, ∀ z : ℂ, obstacleSup Q z ≤ ((Real.posLog (‖z‖ ^ 2) + C : ℝ) : EReal)

/-- `log(t + 1) ≤ log 2 + log t` for `t ≥ 1`. -/
theorem log_add_one_le_log_two_add {t : ℝ} (ht : 1 ≤ t) :
    Real.log (t + 1) ≤ Real.log 2 + Real.log t

/-- **The class is nonempty**: for continuous `Q` with `Q(z) ≥ log|z|² - C` near `∞`, the smooth
subharmonic function `log(|z|² + 1) - C₀` is admissible for some `C₀`. -/
theorem exists_isObstacleAdmissible_log {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    ∃ C₀ : ℝ, IsObstacleAdmissible Q (fun z => ((Real.log (‖z‖ ^ 2 + 1) - C₀ : ℝ) : EReal))

/-- The envelope is never `-∞` (under the hypotheses making the class nonempty). -/
theorem obstacleSup_ne_bot {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) (z : ℂ) :
    obstacleSup Q z ≠ ⊥

/-- **`Q̌` is finite**: the real obstacle function is the envelope. -/
theorem coe_obstacle {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) (z : ℂ) :
    ((obstacle Q z : ℝ) : EReal) = obstacleSup Q z

/-- `Q̌ ≤ Q` (field `obstacle_le` of `CS.BulkPotential`). -/
theorem obstacle_le {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) (z : ℂ) :
    obstacle Q z ≤ Q z

/-- The lower bound `log|z|² - C ≤ Q̌(z)` (the `O(1)` of p. 11 from below). -/
theorem log_sub_le_obstacle {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    ∃ C : ℝ, ∀ z : ℂ, Real.log (‖z‖ ^ 2) - C ≤ obstacle Q z

/-- `Q̌(z) ≤ log|z|² + C` for `|z| ≥ 1` (field `obstacle_growth` of `CS.BulkPotential`). -/
theorem obstacle_growth {Q : ℂ → ℝ} (hQ : Continuous Q) :
    ∃ C : ℝ, ∀ z : ℂ, 1 ≤ ‖z‖ → obstacle Q z ≤ Real.log (‖z‖ ^ 2) + C

/-- The upper semicontinuous regularization of the envelope is admissible: subharmonic by the
envelope theorem, below `Q` (`Q` is continuous) and below `log⁺|z|² + C`
(`CS.exists_obstacleSup_le_posLog`). -/
theorem isObstacleAdmissible_neg_lscRegularization {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsObstacleAdmissible Q (fun z => -TauCeti.lscRegularization
      (fun y => ⨅ s : {s : ℂ → EReal // IsObstacleAdmissible Q s}, -s.val y) z)

/-- The envelope is its own upper semicontinuous regularization. -/
theorem obstacleSup_eq_neg_lscRegularization {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) (z : ℂ) :
    obstacleSup Q z = -TauCeti.lscRegularization
      (fun y => ⨅ s : {s : ℂ → EReal // IsObstacleAdmissible Q s}, -s.val y) z

/-- **The envelope is admissible** (envelope theorem): `Q̌` is subharmonic, `Q̌ ≤ Q`, and
`Q̌(z) ≤ log|z|² + O(1)`. -/
theorem isObstacleAdmissible_obstacleSup {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsObstacleAdmissible Q (obstacleSup Q)

/-- **`Q̌` is the greatest admissible function** ("the maximal subharmonic function that
satisfies `Q̌ ≤ Q` and `Q̌ = log|z|² + O(1)`", p. 11). -/
theorem isGreatest_obstacle {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsGreatest {s | IsObstacleAdmissible Q s} (fun z => ((obstacle Q z : ℝ) : EReal))

/-- **The paper's literal definition** (p. 11): `Q̌` is also the greatest element of the class of
subharmonic `s ≤ Q` with the two-sided bound `s(z) = log|z|² + O(1)`. -/
theorem isGreatest_obstacle_twoSided {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsGreatest {s : ℂ → EReal | IsSubharmonicOn s univ ∧ (∀ z, s z ≤ ((Q z : ℝ) : EReal)) ∧
        ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ((Real.log (‖z‖ ^ 2) - C : ℝ) : EReal) ≤ s z ∧
          s z ≤ ((Real.log (‖z‖ ^ 2) + C : ℝ) : EReal)}
      (fun z => ((obstacle Q z : ℝ) : EReal))

/-- `Q̌` is subharmonic on `ℂ`. -/
theorem isSubharmonicOn_obstacle {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsSubharmonicOn (fun z => ((obstacle Q z : ℝ) : EReal)) univ

/-- `Q̌` is upper semicontinuous. -/
theorem upperSemicontinuous_obstacle {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    UpperSemicontinuous (obstacle Q)

/-- The predroplet `{Q̌ = Q} = {Q - Q̌ ≤ 0}` is closed (`Q - Q̌` is lower semicontinuous). -/
theorem isClosed_predroplet {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hQg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z) :
    IsClosed (predroplet Q)

/-- Under the growth condition (2) the predroplet is compact (`Q - Q̌ ≥ η log|z|² - C > 0` for
`|z|` large). -/
theorem isCompact_predroplet {Q : ℂ → ℝ} (hQ : Continuous Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    IsCompact (predroplet Q)

/-- The growth condition (2) implies `Q(z) ≥ log|z|² - C` near `∞` (with `C = 0`). -/
theorem log_sub_le_of_growth {Q : ℂ → ℝ}
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z) :
    ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → Real.log (‖z‖ ^ 2) - C ≤ Q z

/-- **Bridge to Theorem 1.1**: a potential satisfying the hypotheses of Theorem 1.1 satisfies
`CS.BulkPotential` with `Qc` the true obstacle function `Q̌`. -/
theorem bulkPotential_obstacle {Q : ℂ → ℝ} {U : Set ℂ} (hQ : ContDiff ℝ 2 Q)
    (hgrowth : ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → (1 + η) * Real.log (‖z‖ ^ 2) ≤ Q z)
    (hU : IsOpen U) (han : AnalyticOnNhd ℝ Q U) (hpos : ∀ z ∈ U, 0 < qLap Q z) :
    BulkPotential Q (obstacle Q) U where

```


### `CountingStatistics/Obstacle/Ginibre.lean`

```lean
/-- `ginibreQc = min(|z|², 1 + log max(1, |z|²))`. -/
theorem ginibreQc_eq_min (z : ℂ) :
    ginibreQc z = min (‖z‖ ^ 2) (1 + Real.log (max 1 (‖z‖ ^ 2)))

/-- `ginibreQc` is continuous. -/
theorem continuous_ginibreQc : Continuous ginibreQc

/-- `ginibreQc ≥ 0`. -/
theorem ginibreQc_nonneg (z : ℂ) : 0 ≤ ginibreQc z

/-- The tangent minorants: `a log⁺(e|w|²/a) ≤ ginibreQc w` for `0 < a ≤ 1` (in the variable
`log|w|²`, the left side is the tangent of the convex function `ginibreQc` at `log a`, cut at
`0`). -/
theorem mul_posLog_le_ginibreQc {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (w : ℂ) :
    a * Real.posLog (‖w‖ ^ 2 / (a / Real.exp 1)) ≤ ginibreQc w

/-- The tangent minorant with `a = min(|w|², 1)` touches `ginibreQc` at `w` (both sides are `0`
at `w = 0`). -/
theorem mul_posLog_eq_ginibreQc (w : ℂ) :
    min (‖w‖ ^ 2) 1 * Real.posLog (‖w‖ ^ 2 / (min (‖w‖ ^ 2) 1 / Real.exp 1)) = ginibreQc w

/-- `ginibreQc` is subharmonic on `ℂ` (criterion `CS.isSubharmonicOn_of_forall_lt` with the
tangent minorants `CS.isSubharmonicOn_posLog`). -/
theorem isSubharmonicOn_ginibreQc :
    IsSubharmonicOn (fun z => ((ginibreQc z : ℝ) : EReal)) univ

/-- `ginibreQc` is admissible for the Ginibre potential. -/
theorem isObstacleAdmissible_ginibreQc :
    IsObstacleAdmissible ginibreQ (fun z => ((ginibreQc z : ℝ) : EReal)) where

/-- `Q̌ ≤ ginibreQc` for the Ginibre potential: `Q̌ ≤ |z|²` in the disc, and
`Q̌ ≤ 1 + log|z|²` outside (`CS.IsObstacleAdmissible.le_log_add` with `R = m = 1`). -/
theorem obstacleSup_ginibreQ_le (z : ℂ) :
    obstacleSup ginibreQ z ≤ ((ginibreQc z : ℝ) : EReal)

/-- **The obstacle function of the Ginibre potential** is `ginibreQc`. -/
theorem obstacle_ginibreQ : obstacle ginibreQ = ginibreQc

/-- The predroplet of the Ginibre potential is the closed unit disc (`1 + log t < t` for
`t > 1`). -/
theorem predroplet_ginibreQ : predroplet ginibreQ = closedBall 0 1

/-- The Ginibre potential satisfies the hypotheses of Theorem 1.1 with the true obstacle
function. -/
theorem ginibre_bulkPotential_obstacle :
    BulkPotential ginibreQ (obstacle ginibreQ) (ball 0 1)

/-- The kernel estimates (14), (15), (17) of the Ginibre ensemble hold with the true obstacle
function. -/
theorem ginibre_kernelEstimates_obstacle :
    KernelEstimates ginibreQ (obstacle ginibreQ) (ball 0 1)
      (fun n => corrKernel ginibreQ n (ginibrePoly n))

```

## 6. NOTEBOOK candidates (pp. 11, 14)

- **O1 (C; p. 11, definition of `Q̌`).** "The maximal subharmonic function that satisfies both
  `Q̌ ≤ Q` and `Q̌(z) = log|z|² + O(1)`": (a) "maximal" must be read as *greatest* (pointwise
  largest); its existence is a theorem (upper envelope + usc regularization, and continuity of
  `Q` to keep `Q̌* ≤ Q`), not a definition; (b) the class must be nonempty, which is guaranteed by `Q`
  continuous with `Q(z) ≥ log|z|² - C` near `∞` (true under (2)); it is sufficient, not necessary
  (rv10 F5); (c) the two-sided "`= log|z|² + O(1)`" and the one-sided "`≤`" of p. 14
  (`Subh_τ`, "grow at most like") give the same function: the greatest element of the one-sided
  class satisfies the two-sided bound. Formalization: `isGreatest_obstacle`,
  `isGreatest_obstacle_twoSided` (both with `Q` continuous and `Q ≥ log|z|² - C` near `∞`).
  This refines M07's candidate C5.
- **O2 (C; p. 14).** "Note in particular that `Q̌_1 = Q̌` and `S_{Q,1} = S_Q`": `S_{Q,1} =
  {Q̌ = Q}` is the *predroplet*, which equals `S_Q` only under the standing assumption of
  Theorem 1.2 ("`S_Q` equals the predroplet"); in general `S_Q ⊆ S_{Q,1}`.
- **O3 (C; p. 11).** "the predroplet equals `S_Q ∪ 𝒩` where `𝒩` is a set of measure 0 with
  respect to `σ_Q`": since `S_Q = supp σ_Q ⊆ {Q̌ = Q}` (`Q̌` is harmonic off the closed set
  `{Q̌ = Q}`) and `σ_Q(S_Q^c) = 0`, the statement holds for every continuous `Q` (no
  `C²`/`C^{1,1}` needed) and says only `S_Q ⊆ {Q̌ = Q}`. The
  content of the `C^{1,1}` hypothesis is `ΔQ̌ = ΔQ · 𝟙_{Q̌=Q}` a.e., i.e.
  `σ_Q = ΔQ 𝟙_{predroplet} dA`; possibly this was meant.
- **O4 (T; p. 14).** The `sup{Q(z) : …}` / "Suhb" typos are already N-16. Also "the convex
  body of subharmonic functions": it is a convex set (not a cone, not a body).

## 7. Requests

- **R1 (coordinator).** `CountingStatistics.Obstacle` is not imported by
  `CountingStatistics.lean` (as instructed). To use it in the main results, add
  `import CountingStatistics.Obstacle` there (and in `Main.lean` if the Ginibre corollaries with
  the true `Q̌` should be exported).
- **R2 (coordinator, optional).** With `bulkPotential_obstacle` the main theorems can be
  specialised to `Qc = obstacle Q` (e.g. `theorem11_obstacle`); the remaining hypothesis on the
  obstacle function is then only inside `KernelEstimates Q (obstacle Q) U K` (the quoted (17)).
  The statements of `BulkPotential` need no change.
- **R4 (coordinator).** Add an M15 row to the README §3 module table: `Obstacle.lean`
  (+ `Obstacle/*.lean`) | subharmonic functions (Tau Ceti), obstacle function `Q̌`, predroplet,
  `bulkPotential_obstacle`, Ginibre `Q̌` | M00, M07, Tau Ceti | G13.
- **R3 (coordinator, optional, not done).** Continuity of `Q̌` (400–600 lines, §1.2) and the
  droplet `S_Q = supp ΔQ̌` (Riesz measure of a subharmonic function; larger).

## 8. Risks

- **EReal bookkeeping** (2.8–2.10): the comparison principle is the longest part (≈ 200 lines);
  the helpers 2.5, 2.7, 2.9 isolate the `EReal` arithmetic (`u + ↑(-h)`, `add_coe_le_coe_iff`).
- **`ballMean` of `-u`** is defined through continuous minorants: the only facts used are
  `ContinuousMap.setAverage_le_ballMean` (a continuous minorant bounds the mean from below),
  `ballMean_mono`, `ContinuousOn.ballMean_coe_eq_setAverage` (continuous real functions) and the
  field `ballMean_le`. No Lebesgue integral of an `EReal` function is ever needed.
- **Tau Ceti imports**: `MeanValue.Basic` and `Laplacian.Basic` are imported explicitly (they are
  private imports of `Superharmonic`). All cited names were checked with `#check`.
- **Faithfulness of `IsSubharmonicOn`**: equivalence with the classical (local, circle-mean)
  definition is quoted (§1.1), not formalized; Tau Ceti excludes `u ≡ -∞` per component.
- **Junk values**: `obstacle Q = 0` when the class is empty; every lemma about `obstacle` (except
  `obstacle_growth`, which is junk-safe) carries `hQ`, `hQg`.


## 9. Implementation notes

All 42 `sorry`s are proved; `scripts/lbuild CountingStatistics.Obstacle` builds without warnings.

- **F1 (`Obstacle/Defs.lean`).** The statement-level definitions `IsSubharmonicOn` (Mathlib-only
  form of rv10 F1), `IsObstacleAdmissible`, `obstacleSup`, `obstacle`, `predroplet` now live in
  `CountingStatistics/Obstacle/Defs.lean`, which imports only `CountingStatistics.Defs` and opens
  what `Defs.lean` opens; pasting its body before `end CS` of `Defs.lean` compiles (scratch test).
  `CS.isSubharmonicOn_iff_isSuperharmonicOn` (Subharmonic.lean) is the bridge to Tau Ceti. The
  proved `upperSemicontinuousOn`, `ne_top` are now `hu.1`, `hu.2.1`.
- **F2.** `setAverage_ball_test_eq` takes `{χ} (hχ : Continuous χ)` (no Tietze, no `g`). 2.8 uses
  `TauCeti.ballMean_mono` with the real function `q ↦ -M - h q + δ χ q` and
  `ContinuousOn.ballMean_coe_eq_setAverage`.
- **F3.** 2.14 and 2.16 use `Real.posLog_apply` / `Real.posLog_eq_log`. **F4** is moot.
- **F8.** New helper `harmonicOnNhd_log_normSq_affine`, used in 3.3.
- **New helper** `add_coe_eq_coe_iff` (`x + b = c ↔ x = c - b` for `x ≠ ⊤`), used in 2.9
  (`isClosed_setOf_eq`); `neg_lscRegularization_le` (a continuous real majorant of all admissible
  functions bounds `-lscRegularization (⨅ s, -s)`), used twice in 3.11.
- `log_sub_le_of_growth` was moved before `isClosed_predroplet` (it is used by
  `isCompact_predroplet`); its statement is unchanged.
- Docstrings of `le_of_le_frontier` (F9), `obstacleSup`, `obstacle` (F10) as in the review.
