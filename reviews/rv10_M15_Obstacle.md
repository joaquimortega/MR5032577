# Review rv10 — M15 `Obstacle.lean`, `Obstacle/{Subharmonic,Basic,Ginibre}.lean`

Referee: independent (I did not write this module). Scope: `blueprint/M15_Obstacle.md`,
`CountingStatistics/Obstacle.lean`, `CountingStatistics/Obstacle/{Subharmonic,Basic,Ginibre}.lean`
at `rv/rv10-obstacle` `7aa1369`. Interfaces checked against `Defs.lean`, M07
(`Ginibre/Basic.lean`, `Ginibre/Estimates.lean`) and Tau Ceti `b1f62893`
(`Harmonic/Superharmonic.lean`, `MeasureTheory/Integral/Average/Ball.lean`,
`Topology/Semicontinuity/Regularization.lean`, `Harmonic/MeanValue/Basic.lean`). Paper: PDF
pp. 6, 7, 11, 13, 14 (page images); TeX used for searching only.

## Summary verdict

| Module | Verdict |
|---|---|
| M15 (`Obstacle/*.lean`, doc §§1–8) | **minor fixes**. F1 is **major** if, as R2 and the task intend, `obstacle Q` is to appear in pinned or comparator statements. In that case it must be fixed before the freeze. |

**Blockers: none.** Every one of the 42 `sorry` statements, and the proved ones, is true as
written. I looked for counterexamples at the edge cases (`Ω = ∅`, `Ω` disconnected, `V` not open,
`r ≤ 0`, `R ≤ 0`, `z = 0` with `Real.log 0 = 0`, `w = 0` with `0/0`, the empty admissible class,
`⊥` values, `x + ↑b` with `x = ⊤, ⊥`) and found none (§A). The definitions are faithful to the
classical notions (§B). The proof route closes. I compiled eleven of the doc's proofs, following it
literally, including the comparison principle 2.10 from its helpers.

**Majors: F1 (conditional), design and interface.** The definitions that main statements would use
(`IsSubharmonicOn`, `IsObstacleAdmissible`, `obstacle`) depend on Tau Ceti and are not in
`Defs.lean`. README §2.10 requires a Mathlib-only `Defs.lean`, which is copied into
`CSChallenge.lean`. Fix: use the Mathlib-only equivalent definition below; I checked that it
elaborates with `import Mathlib` only and proved its equivalence with the current definition.

### What was checked mechanically
* `scripts/lbuild CountingStatistics.Obstacle` **builds**. The only warnings are 42
  `declaration uses 'sorry'` (16 in `Subharmonic.lean`, 19 in `Basic.lean`, 7 in `Ginibre.lean`),
  matching the doc's count and its "proved already" list.
* Doc §5 against the files: every declaration header matches verbatim (script, whitespace
  normalised). All lines are ≤ 100 characters.
* `python3 scripts/check_binders.py CountingStatistics`: 0 binders to review. I also read every
  `⨆`/`⨍` by hand.
  * `obstacleSup` is `⨆ (s) (_ : IsObstacleAdmissible Q s), s z` and is fine.
  * In `setAverage_ball_test_eq` the left `⨍` body is parenthesised. The `=` (precedence 50) ends
    the body (precedence 60), and the right-hand `δ * ⨍ q in ball z r, χ q` is the intended
    trailing average.
  * `setAverage_ball_tent_pos` is fine.
* About 120 Mathlib and Tau Ceti names cited by the doc were checked with `#check` under
  `lake env lean`, and the output was swept for both errors and deprecation warnings. All exist,
  with three exceptions (F3, F4, F7):
  * `continuousOn_iff_continuous_restrict` is **deprecated**.
  * `Real.posLog_def` is function-level.
  * `IsCompact.exists_mem_frontier_isMaxOn_of_le_setAverage_ball` exists but is **not in the
    import closure**.
* Signatures checked, the delicate ones:
  * `UpperSemicontinuousWithinAt.add'`: it finds its instances on `EReal`.
  * `EReal.continuousAt_add`, `ContDiffAt.laplacian_comp_norm_sq`
    (`4‖x‖²ρ'' + 2·finrank·ρ'`), `LowerSemicontinuousAt.le_lscRegularization`,
    `TauCeti.lscRegularization_le`.
  * `TauCeti.IsSuperharmonicOn.lscRegularization_iInf` (`hΩ : IsOpen Ω`, lower bound `↑c ≤ F i y`).
  * `TauCeti.mul_le_setIntegral_ball_of_laplacian_nonneg` (`ContDiffOn` on the open ball,
    `ContinuousOn` on the closed ball).
  * `InnerProductSpace.HarmonicOnNhd.setAverage_ball_eq`, `UpperSemicontinuousOn.exists_isMaxOn`,
    `Real.posLog_eq_zero_iff` (`|x| ≤ 1`), `setIntegral_pos_iff_support_of_nonneg_ae`,
    `frontier_closedBall'` (any `r`, also `r = 0`), `EReal.toReal_le_toReal`,
    `LowerSemicontinuous.isClosed_preimage`.
* **Doc proofs compiled in scratch, following the doc literally** (only syntactic adjustments,
  such as `show` or `simpa` for beta-redexes; files in
  `/tmp/claude-1000/s/569030443773/scratchpad/rv10/Try{1,2,3,4}.lean`):
  * 2.2 `isSubharmonicOn_of_contDiffOn` (≈ 25 lines) and 2.3 `isSubharmonicOn_of_forall_lt`
    (≈ 25).
  * 2.4 envelope (8) and 2.5 `upperSemicontinuousOn_add_coe` (4).
  * 2.9 `exists_le_add_eq` (≈ 35) and 2.12 `laplacian_log_normSq_add` (≈ 30).
  * 3.10 `obstacle_growth` from 3.5 (12) and 3.12 `obstacleSup_eq_neg_lscRegularization` from 3.11
    (6).
  * 4.2 `mul_posLog_le_ginibreQc` (≈ 40, all `nlinarith` steps close) and 4.3
    `mul_posLog_eq_ginibreQc` (≈ 20).
  * 2.10 `le_of_le_frontier` from its helpers 2.8 and 2.9 (≈ 45 lines, `Try5.lean`). This is the
    lemma the task singled out.
  * The minorant and mean steps 3–4 of 2.8 by a Tietze-free route (F2).
  * The proposed Mathlib-only definition and its equivalence with the current one (F1, ≈ 30
    lines).
  * The proposed statements of F2 (elaborates with `sorry`) and F8 (proved, 4 lines), in
    `Try5.lean`.

## A. Truth of the statements

**Comparison principle `IsSubharmonicOn.le_of_le_frontier` (Subharmonic.lean:169): true.**
* A pointwise `u ≤ h` on `frontier Ω` is enough here because `u` is subharmonic on `V ⊇ closure Ω`.
  It is therefore upper semicontinuous *relative to `V`*, hence relative to `closure Ω`, so
  `limsup_{Ω ∋ z → ζ} u(z) ≤ u(ζ) ≤ h(ζ)` at every boundary point.
* The proof uses exactly this: the maximum of `u + ↑(-h)` is taken over the compact `closure Ω`,
  via 2.9 (`upperSemicontinuousOn_add_coe` on `K = closure Ω ⊆ V`). The maximum `M` is finite
  because `u ≠ ⊤` on `V`.
* A non-open `V` is harmless. 2.7's hypothesis `V ∈ 𝓝 y` is only invoked at points `y` of an open
  ball `ball z r ⊆ closedBall z r ⊆ Ω ⊆ V`. The mean inequality is only used on discs
  `closedBall z r ⊆ Ω`.
* The farthest-point step works also when the farthest point is `z₀` itself (`d = 0`):
  `frontier_closedBall'` holds for every `r`, and `frontier {z₀} = {z₀}`.
* Edge cases. `Ω = ∅` is vacuous. A disconnected `Ω` is fine because the argument is local at a
  maximum point. If `u ≡ ⊥` on `Ω`, `hux` never fires.
* Limitation (not a defect): the lemma does not cover a `u` that is subharmonic only in `Ω`, with a
  `limsup` boundary condition. All uses (annuli in 3.3, `V = univ`) are covered (F9).

**Local step `eqOn_ball_of_le` (2.8): true.**
* The bump `χ` may stick out of `closedBall z r`. The minorant only has to hold on
  `closedBall z r`, and off `ball y ρ` it reduces to `hle`.
* `⨍_{B(z,r)} χ > 0` because `y ∈ ball z r` (2.6).

**Approximation criterion `isSubharmonicOn_of_forall_lt` (2.3): true for arbitrary `Ω`.**
* It needs `x ∈ Ω` (from `0 < r`, `closedBall x r ⊆ Ω`) and `v ≤ U` on `closedBall x r ⊆ Ω`
  (`ballMean_mono`).
* If `U x = ⊥`, the premise `↑b < U x` is never met, and the mean inequality is the contradiction
  `-U x = ⊤ < ballMean`.
* Compiled.

**`isSubharmonicOn_of_contDiffOn` with `Ω` not open: true.**
* The four fields only use: `f` continuous on `Ω`; `ContDiffOn` on open balls `⊆ Ω`, where
  `ContDiffOn` gives `ContDiffAt`; and `Δ f` at points of those balls.
* Compiled.

**`isGreatest_obstacle_twoSided`: true.**
* `R ≤ ‖z‖ → A ∧ B` parses as intended.
* One `C := max C₁ C₂` serves both sides: `C₁` from 3.9, a global lower bound that is valid at
  `z = 0` too (`log 0 = 0`, `Q̌(0) ≥ log 1 - C₀`); `C₂` from 3.10, with `R = 1`.
* Every member of the two-sided class is admissible (drop the lower half).

**Junk values.**
* `obstacleSup ≠ ⊤` always (`≤ Q`).
* `obstacleSup Q z = ⊥` exactly when every admissible `s` has `s z = ⊥`. This includes the empty
  class, but is not limited to it. For a discontinuous `Q` it happens with a nonempty class: take
  `Q = Real.log ‖·‖²` (so `Q 0 = 0`). Then `log|z|²` with `⊥` at `0` is admissible, and the
  sub-mean inequality at `0` forces `s 0 ≤ log r² - 1 → -∞`. So `obstacleSup Q 0 = ⊥` and
  `obstacle Q 0 = 0`.
* Under `hQ`, `hQg` it never happens (`coe_obstacle`). No theorem is affected (F10).
* Every lemma about `obstacle` carries `hQ`, `hQg`, except `obstacle_growth`, which is junk-safe.
  Its `⊥` branch gives `0 ≤ log‖z‖² + max C₁ 0` for `‖z‖ ≥ 1` (compiled).
* `obstacle_le` really needs a nonemptiness hypothesis: for `Q = -|z|²` the class is empty
  (Liouville), so `obstacle = 0 > Q`.
* `mul_posLog_eq_ginibreQc` at `w = 0`: `0 · log⁺(0/0) = 0 = ginibreQc 0` (compiled, `simp`).
* `log_sub_le_obstacle` at `z = 0`: fine, see above.
* `exists_radius_le_mul_log_sub`, `closure_annulus_subset`, `frontier_annulus_subset`: true for
  all `R, R'` (empty annulus when `R ≥ R'`).
* `IsObstacleAdmissible.growth` with `R ≤ 0` only adds the junk constraint `s 0 ≤ C`, and the
  existential is monotone in `R`. Harmless.

**EReal arithmetic.** The only sums are `x + ↑b` with `b` real (`add_coe_le_coe_iff`, proved
correctly in all three cases, and `upperSemicontinuousOn_add_coe`), so `⊤ + ⊥` never arises. All
other bounds are coercions of real expressions.

**Hypotheses.** Each hypothesis is used by the written proof.
* `obstacleSup_eq_neg_lscRegularization` holds without `hQg`: when the class is empty both sides
  are `⊥`, since `⨅ ∅ = ⊤`, `lscReg ⊤ = ⊤` and `-⊤ = ⊥`. The written proof uses `hQg` through 3.11,
  so keeping it is consistent with the linter. No change needed.

## B. Faithfulness of the definitions

**`IsSubharmonicOn u Ω := TauCeti.IsSuperharmonicOn (fun z => -u z) Ω` (volume), fully unfolded.**
1. `LowerSemicontinuousOn (-u) Ω` (relative to `Ω`), i.e. `u` is usc on `Ω`.
2. `-u x ≠ ⊥` on `Ω`, i.e. `u < ⊤`; `u = ⊥` (`-∞`) is allowed.
3. For **every** `x`, `r > 0` with `closedBall x r ⊆ Ω` (global, all radii, not local):
   `TauCeti.ballMean (-u) x r ≤ -u x`. Here
   `ballMean s x r = ⨆ φ : C(ℂ, ℝ), (φ ≤ s on closedBall x r), ↑(⨍_{ball x r} φ)`. Negated, this
   reads: `u x ≤ ⨍_{B(x,r)} ψ` for every continuous majorant `ψ` of `u` on the closed disc.
4. Every connected component of `Ω` has a point with `u ≠ ⊥`.

**The mean is the Lebesgue mean.**
* For `u` usc with `u < ∞` on the compact `D̄ = closedBall x r`, `u` is bounded above there.
* It is the decreasing limit of continuous majorants, e.g. Lipschitz
  `max(-n, sup_{y ∈ D̄}(u(y) - n|·-y|))`, which are already defined on `ℂ` and real-valued. The
  cap `-n` handles `u ≡ -∞` on `D̄`.
* By monotone convergence the infimum of `⨍_B ψ` equals the Lebesgue mean `⨍_B u ∈ [-∞, ∞)`.
  The circle is null, so open and closed disc agree.
* So 3 is the area sub-mean-value inequality on every closed disc in `Ω`.

**Same class as the classical one, on `Ω = univ`.**
* Classical ⇒ ours. This is the direction that matters for "the class is not smaller". A classical
  subharmonic `u` on `ℂ` (Ransford §2.2: usc, `[-∞, ∞)`, local circle sub-mean) satisfies the
  circle inequality on every circle (Ransford Thm 2.4.1, Poisson majorant). Integrating in `r`
  gives the area inequality on every disc, hence 3.
* Ours ⇒ classical. The area inequality on small discs gives the maximum principle (as in 2.8–2.10
  of the doc), hence the Poisson comparison, hence the circle inequality.
* The component clause on `univ` excludes exactly `u ≡ -∞`. This cannot change the supremum of a
  nonempty class, and under `hQ`, `hQg` the class contains `log(|z|²+1) - C₀`.
* Therefore `obstacleSup Q` is the classical `Q̌ = sup{s ∈ SH(ℂ) : s ≤ Q, s ≤ log|z|² + O(1)}`.
  For continuous `Q`, "`s ≤ Q` everywhere" agrees with "`s ≤ Q` q.e.", because a subharmonic `s`
  is the `limsup` of its values off a polar set.

**Non-vacuity.** `obstacle_ginibreQ` is a strong two-sided sanity check of the definition.
* `≥` needs `ginibreQc` to be *in* the class (so the class is not too small).
* `≤` needs the comparison principle *for every member* (so the class is not too large; a flipped
  or weakened mean inequality would make 3.4 unprovable).
* Optional further check: `log|z|²` with value `⊥` at `0` is subharmonic. It is the decreasing
  limit of `log(|z|²+δ)` (Tau Ceti `IsSuperharmonicOn.iSup_of_directed` on the negatives). This
  exercises the `-∞` values, which no current statement does. Not required.

**`IsObstacleAdmissible`, `obstacleSup`, `obstacle`, `predroplet`.** Faithful to p. 11 and to
`Subh_1` of p. 14 (one-sided growth). `isGreatest_obstacle_twoSided` gives the paper's literal
two-sided form. The quotes in the docstrings match the PDF.

**Ginibre (`ginibreQc`, `obstacle ginibreQ = ginibreQc`).** Correct.
* `ginibreQc` is `|z|²` on `D̄` and `1 + log|z|²` outside. It is continuous and `C¹` across
  `|z| = 1`: the radial derivatives `2r` and `2/r` agree at `r = 1`.
* In `t = log|z|²` it is `e^t` for `t ≤ 0` and `1 + t` for `t > 0`, a convex function. Its tangent
  at `t₀ = log a ≤ 0` is `a(1 + t - log a) = a log(e|z|²/a)`, so the minorants
  `a log⁺(e|z|²/a)`, `0 < a ≤ 1`, are its tangents cut at `0 ≤ ginibreQc`.
* 4.2 and 4.3 compile. The classical value agrees: `σ = 𝟙_D dA`, `Q̌ + 2U_Q = 1`.
* The `≤` direction (outside the disc, `le_log_add` with `R = m = 1`) is correct, since
  `ginibreQ = 1 = log 1 + 1` on the unit circle.

## C. Findings

**F1 (major if `obstacle` is to enter pinned/comparator statements; otherwise minor). Design
conformance (README §2.10) and interface. `Obstacle/Subharmonic.lean:53`,
`Obstacle/Basic.lean:47–65`.**

*Problem.*
* The task says these definitions "will be trusted by the main theorems". Doc R2 proposes
  `theorem11_obstacle` and exporting the Ginibre corollaries with the true `Q̌`.
* But every definition of a ★ statement must be in `Defs.lean`, which imports only Mathlib and is
  copied verbatim into `CSChallenge.lean` (README §2.10; `lakefile`: `CSChallenge` has no Tau Ceti
  import).
* `IsSubharmonicOn` is defined through `TauCeti.IsSuperharmonicOn` and `TauCeti.ballMean`, so
  `obstacle Q` cannot be stated in the challenge.
* The current form is also harder to trust: the reader must unfold two Tau Ceti definitions
  through a sign flip (sub = −super, minorants of `-u`).

*Fix (verified).* Move the following Mathlib-only definition, together with
`IsObstacleAdmissible`, `obstacleSup`, `obstacle` and `predroplet` unchanged, to `Defs.lean`. I
checked that the block elaborates under `import Mathlib` alone
(`scratchpad/rv10/DefsProposal.lean`):
```lean
/-- A function `u : ℂ → [-∞, ∞]` is **subharmonic** on `Ω` if it is upper semicontinuous on `Ω`,
`< +∞` there, satisfies `u x ≤ ⨍_{B(x,r)} φ` for every closed disc `closedBall x r ⊆ Ω`
(`r > 0`) and every continuous majorant `φ` of `u` on that disc (for `u` usc this is the area
sub-mean-value inequality `u x ≤ ⨍_{B(x,r)} u`), and is not identically `-∞` on any connected
component of `Ω`. -/
def IsSubharmonicOn (u : ℂ → EReal) (Ω : Set ℂ) : Prop :=
  UpperSemicontinuousOn u Ω ∧ (∀ x ∈ Ω, u x ≠ ⊤) ∧
    (∀ ⦃x : ℂ⦄ ⦃r : ℝ⦄, 0 < r → closedBall x r ⊆ Ω → ∀ φ : C(ℂ, ℝ),
      (∀ y ∈ closedBall x r, u y ≤ (φ y : EReal)) →
        u x ≤ ((⨍ y in ball x r, φ y : ℝ) : EReal)) ∧
    ∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊥
```

Add in `Obstacle/Subharmonic.lean` the bridge
```lean
theorem isSubharmonicOn_iff_isSuperharmonicOn {u : ℂ → EReal} {Ω : Set ℂ} :
    IsSubharmonicOn u Ω ↔ TauCeti.IsSuperharmonicOn (fun z => -u z) Ω
```
* Proof: `TauCeti.isSuperharmonicOn_iff`, with `φ ↦ -φ`, `average_neg`, `EReal.le_neg`,
  `EReal.lt_neg_comm`, `EReal.neg_eq_bot_iff`, `EReal.neg_eq_top_iff`. It compiles in ≈ 30 lines
  (`scratchpad/rv10/Try1.lean`, `isSubharmonicOn'_iff`).
* The doc's uses of `hu.lowerSemicontinuousOn`, `hu.ne_bot`, `hu.ballMean_le`,
  `hu.exists_ne_top` and `.congr` become `(isSubharmonicOn_iff_isSuperharmonicOn.1 hu).…`. The
  proved `IsSubharmonicOn.upperSemicontinuousOn` and `.ne_top` become `hu.1` and `hu.2.1`.
* Nothing else in the doc changes: §2.2–2.4 and 2.8 already go through the Tau Ceti fields.

If the coordinator decides instead that M15 stays outside the comparator, say so in README §1/§3
and in the module docstring. F1 is then minor: the new docstring is still worth adopting for
readability.

**F2 (minor; proposes a helper statement change before the freeze). 2.8 and
`setAverage_ball_test_eq` (`Subharmonic.lean:133`).**
* The Tietze extension `h̃` and the parameter `g` are unnecessary. In step 4, use
  `TauCeti.ballMean_mono` with the real function `q ↦ -M - h q + δ χ q`, which is a minorant of
  `-u` on `D̄`. Then use `ContinuousOn.ballMean_coe_eq_setAverage`: that function is continuous on
  `D̄` because `h` is harmonic there.
* This gives `↑(⨍_B (-M - h + δχ)) ≤ ballMean (-u) z r ≤ -u z` directly. Compiled in
  `scratchpad/rv10/Try1.lean`, last-but-one example, ≈ 20 lines.
* It also removes the deprecated name of F4. New statement:
```lean
theorem setAverage_ball_test_eq {h : ℂ → ℝ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : HarmonicOnNhd h (closedBall z r)) {χ : ℂ → ℝ} (hχ : Continuous χ) (M δ : ℝ) :
    ⨍ q in ball z r, (-M - h q + δ * χ q) = -M - h z + δ * ⨍ q in ball z r, χ q
```
* Integrability of `h` on the ball: `(hh.continuousOn.integrableOn_compact
  (isCompact_closedBall z r)).mono_set ball_subset_closedBall`.
* 2.8 step 2 is deleted. Step 3 checks `↑(-M - h q + δ χ q) ≤ -u q` for `q ∈ D̄`, with the same
  case split.

**F3 (minor). 2.14 and 2.16 cite `Real.posLog_def`.** It is function-level
(`log⁺ = max 0 (log ·)`). The pointwise lemma is `Real.posLog_apply : log⁺ x = max 0 (log x)`
(`rfl`). `Real.posLog_eq_log_max_one` is also handy for 4.1 (`ginibreQc = min(|z|², 1 + log⁺|z|²)`).

**F4 (minor). 2.8 step 2 cites `continuousOn_iff_continuous_restrict`, which is deprecated.** Use
`continuousOn_iff_continuous_domRestrict`, as Tau Ceti does. The deprecation warning would break
the no-warnings rule (README §2.10). The point is moot if F2 is adopted.

**F5 (minor, doc). §1.2 "which make the class nonempty (otherwise `obstacleSup = ⊥` …)", and
NOTEBOOK candidate O1(b) "the class must be nonempty, which needs …".**
* `hQ` and `hQg` are *sufficient*, not necessary. For `Q` bounded below, constants are admissible:
  for `Q ≡ 0` the class is nonempty and `Q̌ ≡ 0`, by Liouville for subharmonic functions bounded
  above.
* The junk case arises, e.g., for `Q = -|z|²`: the class is empty, so `obstacle = 0` and
  `obstacle_le` fails.
* Rephrase: "`hQ`, `hQg` guarantee nonemptiness; without some such hypothesis the class can be
  empty (e.g. `Q = -|z|²`), and then …".

**F6 (minor, doc accuracy). §1.1 "Other libraries checked".**
* "Sibling projects … contain only `IsSubharmonicWeight` structures" is inaccurate:
  * `MR1612330` (Bruna–Ortega-Cerdà) has `IsWeakLaplacian Ω u μ` (distributional Laplacian equal to
    a measure) and results on subharmonic `L^p` functions.
  * `MR1340337` and `MR2006561` have Hörmander's `∂̄` estimate (`Dbar/Hormander.lean`).
* None of these provides usc `[-∞, ∞)`-valued subharmonic functions, envelopes or a comparison
  principle, so the conclusion stands.
* No `paperlib` was found. Searches run:
  * `find ~ -maxdepth 8` for `*paperlib*`, `*paper_lib*`, `*paper-lib*` (case-insensitive).
  * `find / -maxdepth 6 -iname '*paperlib*'`, and `find / -xdev -iname '*paperlib*'` (time-capped
    at 100 s, errors discarded).
  * A grep of `~/cloud/papers/Lean/lean.txt`, the sibling `CLAUDE.md` and `lakefile*`, and
    `~/.claude/CLAUDE.md`.
  * The lake `require` names of all sibling projects: only `mathlib` and `TauCeti`.
* For R3, list the tools that exist:
  * `IsWeakLaplacian` (sibling; the Riesz measure `ΔQ̌` for the droplet `supp ΔQ̌`).
  * Tau Ceti's `exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere` (Dirichlet problem
    on balls, `PDE/PoissonIntegral/Ball.lean`).
  * `harmonicOnNhd_of_setAverage_ball_eq` (converse mean-value theorem, `MeanValue/Converse.lean`).

  The Poisson-modification step, which the doc rates as the main cost of continuity of `Q̌`, can
  use these. The 400–600-line estimate should be revisited with them.

**F7 (minor). §1.3 and 2.10 cite `IsCompact.exists_mem_frontier_isMaxOn_of_le_setAverage_ball`
as the model.** It exists (`TauCeti/MeasureTheory/Integral/SubMeanValue.lean:64`) but is not in
the import closure of `Obstacle/*.lean`: none of the files they import re-exports
`SubMeanValue.lean`, and `#check` fails. Mark it "model only, not imported", so that an implementer does not try to call it.

**F8 (minor, proof length). 3.3 `IsObstacleAdmissible.le_log_add_mul` (≈ 55 lines) is tight.**
* It contains the harmonicity of `h_ε` on `closure Ω` (rewrite to `c • log‖·‖² + const`,
  `HarmonicAt.add`, `harmonicAt_const`), two boundary cases and the comparison call.
* Add a helper in `Subharmonic.lean`. It is proved in 4 lines in `scratchpad/rv10/Try5.lean`:
  `(harmonicOnNhd_log_normSq w hw).const_smul.add harmonicAt_const`, then `convert … using 1`.
```lean
theorem harmonicOnNhd_log_normSq_affine (c d : ℝ) :
    HarmonicOnNhd (fun w : ℂ => c * Real.log (‖w‖ ^ 2) + d) {0}ᶜ
```
  Then 3.3 uses `(harmonicOnNhd_log_normSq_affine (1 + ε) (m - ε * Real.log (R ^ 2))).mono` after
  `funext; ring`.

**F9 (minor, docstring). `le_of_le_frontier` (`Subharmonic.lean:166`).** Add "(since `u` is upper
semicontinuous on `closure Ω ⊆ V`, a pointwise boundary inequality suffices; the lemma does not
cover `u` subharmonic only in `Ω`)". This records the limitation of §A for future users, e.g. an
equilibrium or droplet module.

**F10 (minor, docstrings). `obstacleSup` (`Basic.lean:52`) and `obstacle` (`Basic.lean:57`).**
* "`⊥` if the class is empty" is true but incomplete.
* "otherwise the junk value is `0` (empty class)" suggests that non-finiteness only comes from an
  empty class, which is false: see the `Q = log|z|²` example in §A. It also suggests that the class
  is empty whenever the hypotheses fail, which is false too (F5).
* Suggested wording for `obstacle`: "It is finite when `Q` is continuous with `Q(z) ≥ log|z|² - C`
  near `∞` (`CS.coe_obstacle`). Wherever the envelope is `-∞` (for instance when the class is
  empty) the junk value is `0`."
* No statement changes.

No other findings.
* Interfaces: M07's `ginibreQc_le`, `ginibreQc_le_log_add_one`, `ginibre_bulkPotential` and
  `ginibre_kernelEstimates` exist with the forms used.
* Duplication: nothing duplicated. Tau Ceti's `harmonicOnNhd_log_norm_sub_of_finrank_eq_two`
  overlaps `harmonicOnNhd_log_normSq`, but the latter is already proved in four lines. M07 has no
  continuity or nonnegativity lemma for `ginibreQc`.
* Proof sizes: per-proof estimates are ≤ 55 lines and plausible (2.9 took 35 lines in my test).

## D. NOTEBOOK candidates (re-checked against PDF pp. 11, 14)

* **O1 (C, p. 11): confirmed, with the correction of F5 to (b).**
  * (a) "Maximal" must be read as *greatest*, and its existence is a theorem.
  * (c) The one-sided class (p. 14 `Subh_τ`) and the two-sided class (p. 11) give the same
    greatest element, under `Q ≥ log|z|² - C` near `∞`, which follows from (2).
* **O2 (C, p. 14): reject.** "`S_{Q,1} = S_Q`" is correct where it stands. Section 4 opens with
  "Under the conditions of Theorem 1.2" (p. 13). Theorem 1.2 (p. 7) assumes that `S_Q` "is
  simply connected, has a smooth boundary, and that it equals the predroplet". p. 6 states the
  assumption too: "We additionally assume that `S_Q` equals the so-called predroplet". At most this is a one-line
  remark that the equality uses that assumption.
* **O3 (C, p. 11): confirmed.**
  * `𝒩 := predroplet \ S_Q` lies outside `supp σ_Q`, so `σ_Q(𝒩) = 0` automatically. "Predroplet
    `= S_Q ∪ 𝒩` with `σ_Q(𝒩) = 0`" is therefore equivalent to `S_Q ⊆ predroplet`.
  * That inclusion holds for every continuous `Q` with (2): `Q̌` is harmonic on the open set
    `{Q̌ < Q}`.
  * The `C²`/`C^{1,1}` hypothesis is not what makes the sentence true. Its real content is
    `σ_Q = ΔQ 𝟙_{predroplet} dA`.
* **O4 (T, p. 14): confirmed**: "convex body" should be "convex set". Fold it into N-16 next to the
  existing "`sup{Q(z) : …}`" and "Suhb" items.
* No new candidates.

## E. Requests (to the coordinator)

* Decide F1 before the freeze. Either move the definitions to `Defs.lean` in the Mathlib-only
  form, or record in README that `obstacle` is outside the comparator.
* Doc R1, R4 (import, README row) as proposed.
