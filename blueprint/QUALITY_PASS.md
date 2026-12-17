## Quality pass (Tau Ceti filters)

Pass of December 2026 on the finished modules. The criteria are those of the companion projects
(`../MR1676043/blueprint/QUALITY_PASS.md`, `../MR1612330/blueprint/QUALITY_PASS.md`). The pass
started at commit `397d2d6` and ran on branch `qp/quality-pass`.

**Scope.** It covers the 60 files of `CountingStatistics/` outside `EdgeTheorem.lean`,
`EdgeTheorem/**`, `MatrixModel.lean` and `MatrixModel/**`: 59 at the start, plus the new
`Asymptotics.lean`. The 16 files left out were still being implemented (M12e, M17) and will get
a second pass once their implementation is done. While their implementers were working, this
pass:

* renamed, removed and changed no declaration that they reference by name. Before each change it
  grepped the main repository and the worktrees `wt-cs/m12e-edge-theorem` and
  `wt-cs/m17-matrix-model`;
* left their implicit uses working. `EdgeTheorem/Near` and `MatrixModel/Weyl` resolve the removed
  instances `SFinite dA` and `SigmaFinite dA` implicitly; Lean now derives them from the Haar
  instance `isAddHaarMeasure_dA`. Compiling their current files against this branch confirmed it
  (see below);
* changed no pinned statement and did not touch `Defs.lean`.

The mechanical filters all pass on the final tree:

* `grep` finds no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint`,
  `have _ := h` or `_h` workaround in the files in scope.
* `scripts/lbuild CountingStatistics` gives 0 errors. It gives no warning from a file in scope;
  the only warnings are the `declaration uses 'sorry'` of the scaffolds `EdgeTheorem*`. The
  library is linted with the Mathlib standard set (`weak.linter.mathlibStandardSet`,
  `unusedVariables.analyzeTactics`, `longFile = 1500`).
* `scripts/lbuild CountingStatistics.MatrixModel` builds, with 0 errors and only `sorry`
  warnings: on this branch it is still the scaffold of `397d2d6`. `MatrixModel` is not imported by
  `CountingStatistics.lean` (see below).
* Every file in scope has the copyright header and a module docstring.
* All 60 in-scope files are in the import closure of `CountingStatistics.lean`. The new
  `Asymptotics.lean` is reached through `RiemannSum` and `Polarization`.
* No line is longer than 100 characters. No file is longer than 1500 lines; the longest is
  `GinibreEdge/Asymptotics.lean`, at 1070.
* The Mathlib environment linters (`#lint in CountingStatistics`, 14 linters) report
  0 errors in 1177 declarations (plus 620 automatically generated ones).
* `python3 scripts/check_binders.py CountingStatistics`: 0 binders to review.
* `python3 scripts/pinned_block.py` regenerates README §4 unchanged (86 statements).
* `python3 scripts/extract_statements.py && python3 scripts/make_challenge.py` regenerate
  `comparator/statements.lean`, `CSChallenge.lean` and `comparator/config.json` byte for byte
  (60 theorems). `scripts/lbuild CSChallenge` builds, with only the 60 intended `sorry` warnings.
* `scripts/check_statements.py 397d2d6 .` reports no pinned statement. It lists only the
  19 helper declarations that were removed; the table below gives the reason for each one.

```
Quality pass:
- Q1 Mathlib/Tau Ceti duplicates: changed — the following helpers duplicated a library lemma and
  were removed; their callers now use the library lemma: `exists_pos_forall_le_of_isCompact`
  (Polarization/Local, Mathlib's `IsCompact.exists_forall_le'`), `hasDerivAt_fst`
  (Polarization/Partial, Tau Ceti's `hasDerivAt_slice_left`), `lintegral_swap3` (Bulk/Compare,
  Tau Ceti's `lintegral_lintegral_lintegral_rotate`), `integral_Ioi_comp_add` (Erfc, Tau Ceti's
  `integral_comp_add_right_Ioi`, the same translation written `t + c`), `exists_smooth_cutoff`
  (BV/Basic, a repackaging of Tau Ceti's `IsCompact.exists_contDiff_cutoff_eventuallyEq_one`), and
  Andreief's identity. For the last one, `integrable_det_mul_det` and `integral_det_mul_det` (with
  `det_of_apply_eq_sum`, `det_mul_det_eq_sum` and Algebra's `sum_sum_sign_mul_prod`, the
  combinatorial core of the removed proof) are Tau Ceti's `MeasureTheory.integrable_det_mul_det`
  / `integral_det_mul_det`, generic in the index type and the scalars and stated for the
  transposed matrices. Law.lean uses them through `det_transpose`. Their module and its one
  dependency (`TauCeti.MeasureTheory.Integral.Determinant.Andreief`,
  `TauCeti.LinearAlgebra.Matrix.Determinant.WeightedStar`, Mathlib-only imports) were not yet
  built in the shared package; `scripts/lbuild` built them, which added two oleans to the
  package. `dA` is now known to be an additive Haar measure (Q2), so Mathlib's instances replace
  the seven project instances `sFinite_dA` (Kernel, Reduction), `sigmaFinite_dA` (Law),
  `isAddLeftInvariant_dA`, `isAddRightInvariant_dA` (Gaussian) and the anonymous
  `NullSingletonClass dA`, `IsOpenPosMeasure dA` (Equilibrium/Ginibre). For the same reason
  `dA_lt_top` (Gaussian) is Mathlib's `IsCompact.measure_lt_top`, and the positivity and null-set
  computations of `integral_norm_sq_eval_mul_weight_pos` (OrthoPolys/Moments) now use Mathlib's
  `IsOpen.measure_pos` and `Set.Finite.measure_zero`.

  How the duplicates were found:
  - `exact?` (Mathlib and the 32 Tau Ceti modules imported by the files in scope, project not
    imported, `maxHeartbeats 400000` per lemma) on all 907 theorem statements in scope at the
    start commit. 213 of them elaborate without the project, that is, use only library notions.
    On those 213 it found 2 hits (the first two above), 149 failures and 62 timeouts. The 62
    timeouts were rerun at `maxHeartbeats 10^6`: no hit, 12 failures, and 50 still time out.
    Four of the 62 were found by the other searches and removed anyway (`lintegral_swap3`,
    `integrable_det_mul_det`, `integral_det_mul_det`, `apply_eq_of_notMem_thickening`).
  - Grep of the Mathlib sources and all 71 790 Tau Ceti sources, built or not, for the names of
    the 212 library-only helpers. It found Andreief's identity (above) and
    `exists_pos_forall_dist_lt` (Tau Ceti `HeineCantor`, a different statement about graphs over
    a compact set).
  - Keyword search: cutoffs, translations on `Ioi`, triple Tonelli, trapezoid rule, `erfc`,
    exponential bounds and partial sums, Stirling, Haar measures.

  Kept:
  - the trapezoid rule of RiemannSum. Mathlib's `trapezoidal_error_le` and Tau Ceti's
    `TrapezoidalRule` are for real-valued functions; ours is the Peano-kernel form for
    `ℝ → ℂ`, cell by cell.
  - `mul_exp_neg_le` (GinibreEdge/Poisson, `u e^{-u²/2} ≤ 1`). It is a weaker form of Tau
    Ceti's `mul_exp_neg_sq_div_two_le` (`≤ e^{-1/2}`), with a 3-line proof and a single use.
  - `lintegral_lintegral_lintegral_swap` (Smooth/Transport), a reversal `xyz → zyx` and not the
    rotation of Tau Ceti.
  - `measurable_setLIntegral_ball` (Gaussian; Reduction's copy removed, Q2) and
    `measurable_setLIntegral_compl_ball` (Reduction): Tau Ceti's
    `measurable_setLIntegral_of_measurableSet` is for an integrand that does not depend on the
    parameter, while ours integrate `F w z` over `B(w, r)` or its complement.
  - the `erfc` toolbox (Erfc.lean). Tau Ceti has a complex `erf`/`erfc` library
    (`Analysis/SpecialFunctions/Erf`), not built in the shared package. Relating it to the
    integral definition of `CS.erfc` (Defs.lean, frozen) would be a refactor of the module, not a
    duplicate removal.
  - the one-line wrappers that fix the form used by the callers (`exists_pos_bounds`,
    `exists_pos_forall_dist_lt`, `exists_radius_of_isCompact`, `lowerSemicontinuous_ginibreQ`).
- Q2 project duplicates: changed — the `dA` API is now one public copy with docstrings, in
  `Kernel.lean`, the lowest module imported by all its users:
  - the instance `isAddHaarMeasure_dA`, moved from Printed, replaces the instances listed under
    Q1;
  - `lintegral_dA` stays there; `setLIntegral_dA` moved there from Gaussian and `ae_dA` from
    Bulk/Energy (it was used nowhere);
  - `integral_dA` and `integrable_dA_iff` were already there.

  `ae_dA` and `integrable_dA_iff` replace the inline `unfold dA` proofs, which repeated the
  `smul`-measure argument:
  - Reduction: two a.e. transfers, an integrability proof and the local instance
    `IsAddRightInvariant dA`;
  - GinibreEdge/Variance: `gram_congr_ae`.

  Reduction (namespace `CS.Reduction`) had its own copies of `sFinite_dA`, `dA_ball`,
  `lintegral_dA`, `tendsto_radius` and `measurable_setLIntegral_ball`, all of them already in
  Kernel or Gaussian, which Reduction imports. They are removed.

  `log^k n / √n → 0` had two copies: RiemannSum's `tendsto_log_pow_div_sqrt` and Polarization's
  `tendsto_log_pow_div_sqrt_natCast`. The only module common to both is the frozen `Defs.lean`, so
  the lemma moved to a new file, `Asymptotics.lean` (header, docstring), imported by
  `RiemannSum` and `Polarization`.

  `apply_eq_of_notMem_thickening` (Gaussian, for `tsupport f`) was the special case
  `S = tsupport f` of `apply_eq_of_support_subset_of_notMem_thickening` (Bulk/Energy, `support
  f ⊆ S`). The general lemma moved to Gaussian and the special one was removed; its two callers
  in Smooth/Transport apply the general lemma with `S = L` directly.

  Kept (examined):
  - `exists_pos_bounds` (Bulk/Potential) and `exists_measurable_eqOn` (Smooth/Transport):
    different conclusions.
  - `mem_cthickening_of_ne` (Reduction): a contrapositive form, with `cthickening`.
  - `integral_comp_mul_left_of_norm_eq_one` (Ginibre/Basic, Bochner) and
    `lintegral_comp_mul_left_of_norm_eq_one` (Gaussian, `ℝ≥0∞`).
  - `le_ofReal_inv_mul_of_le_add_mul` (Bulk/Limits) and `scaled_le_inv_mul` (Bulk/Lower): the
    second uses the first.
  - The variants of the orthonormal-polynomial API under different hypotheses (OrthoPolys,
    Moments, Law; `IsOrthonormalPolys.*` versus the growth versus `BulkPotential.*` forms).
  - The repeated one-line inline facts (`0 < √π`, `0 < √n`, `(1 : ℝ) ≤ n`, ...), found by a
    search for identical `have` lines: too short to name.

  No duplicated definition. The only duplicated instances were those of `dA`, listed above.
- Q3 hypotheses: checked — no unused hypothesis, nothing dropped.
  - Binders: the unused-variables linter (with `analyzeTactics`) and `#lint`'s
    `unusedArguments` report no unused hypothesis.
  - Hypotheses under `∀`/`→` inside conclusions: a mutation test, at the start commit. Each
    premise `P → …` and each bounded quantifier `∀ x ∈ s,` / `∀ n ≥ n₀,` of a conclusion
    (50 premises in 31 helpers) was replaced by `True`, and the original proof was re-elaborated
    in a copy of the file. Every proof broke except one: in `ginibre_offdiag_le`
    (Ginibre/Estimates) the threshold `n₀` is `0`, so the bound holds for all `n`. It is kept: the
    statement has the shape of the field `KernelEstimates.offdiag_le` that it proves, and there
    `∃ n₀, ∀ n ≥ n₀` belongs to the interface, not to the helper's hypotheses.
  - Hypotheses implied by others (`IsCompact` with `IsClosed`/`MeasurableSet`, `Continuous` or
    `ContDiff` with `Measurable`/`ContinuousOn`, `0 < x` with `0 ≤ x`/`x ≠ 0`, `1 ≤ n` with
    `0 < n`, `HasCompactSupport f` with `tsupport f ⊆ K`, `Integrable` with
    `AEStronglyMeasurable`): a search over all non-pinned statements found none.
  - Pinned statements (report only): the same mutation test on the 20 premises of the 9
    non-negated pinned statements that have them (`cor58`, `cor58_canonical`, `cor58_droplet`,
    `obstacle_growth`, `norm_diag_sub_le`, `norm_sq_sub_modelKernel_le`,
    `exists_pairEnergy_gaussEnergy`, `lemma42`, `gaussEnergy_smooth_le`) broke every proof. No
    candidate. In the `*_printed_false` statements the premises belong to the printed claim that
    is refuted, so they were not candidates.
- Q4 section variables: checked, no change — the existing `variable` lines (Determinantal,
  Law, OrthoPolys, Cholesky, Polarization/Partial and /Symmetry, BV/Mollify, Algebra, Andreief,
  LogKernel) are fine: the linter `unusedSectionVars` and `#lint unusedArguments` are silent.
  No new `variable` was introduced:
  - the repeated binders (`{Q Qc : ℂ → ℝ} {U : Set ℂ} {K : …} (hQ : BulkPotential Q Qc U) …` in
    Reduction, Polarization, Bulk/*) occur mostly in pinned statements, which must appear
    verbatim in their files;
  - moving the binders of a helper into a `variable` changes its statement text, which
    `scripts/check_statements.py` would report as a change of a frozen statement.
- Q5 proofs: checked, no change — no declaration exceeds 100 lines, docstring included. The
  longest is the pinned `norm_sq_sub_modelKernel_le` (Polarization), at 95 lines, then
  `edgeBound_le_aux` (GinibreEdge/Asymptotics) and `modelKernel_shift_le` (Bulk/Compare), at 89
  each.
  38 declarations have 51–100 lines.
```

### Not applied, and notes for the second pass

* **EdgeTheorem and MatrixModel** (16 files) were outside this pass and get a second pass after
  their implementation. A grep of the two implementation worktrees found:
  - `wt-cs/m12e-edge-theorem`, `EdgeTheorem/Profile.lean:727`, declares
    `CS.tendsto_log_pow_div_sqrt`. That name already existed in `RiemannSum.lean` before the
    pass, and is now in `Asymptotics.lean`. `CountingStatistics.lean` imports both `RiemannSum`
    and `EdgeTheorem`, so after the merge the root fails with a duplicate declaration. The copy in
    `Profile.lean` must be deleted and replaced by `import CountingStatistics.Asymptotics`. The
    problem predates the pass; the pass did not cause it.
  - `EdgeTheorem/Near.lean:143`, `lintegral_dA_restrict`, is `CS.setLIntegral_dA` with its
    arguments swapped. `setLIntegral_dA` now lives in `Kernel.lean`, which `Near` imports.
  - `MatrixModel` is not imported by `CountingStatistics.lean`, so `scripts/lbuild
    CountingStatistics` does not build it. It has to be added to the root when M17 is merged.

  Compatibility of this branch with the work in progress. Each file below was compiled with
  `lean -o` against the oleans of this branch, in import order:
  - M17 was merged into `main` during the pass (`a8a7875`, fully proved; it changed only
    `MatrixModel*` and `blueprint/M17_MatrixModel.md`). All 8 `MatrixModel` files of `a8a7875`
    compile against this branch with no error and no warning. That includes `Weyl`, which imports
    `Determinantal.Law` and uses `Measure.pi` over `dA`.
  - The 9 `EdgeTheorem` files of `wt-cs/m12e-edge-theorem` (at `c2da5e8`, with the uncommitted
    `Lemma61` of that moment) compile with no error; the only warnings are their `sorry`s.
  - Name clashes: the only names declared both in scope and in those worktrees are the
    `tendsto_log_pow_div_sqrt` above and `continuous_qLap`. The latter is harmless:
    `CS.Reduction.continuous_qLap` and `CS.EdgeGeometry.continuous_qLap` live in different
    namespaces.
* **`module` files.** Tau Ceti's files are modules, but README §2.10 prescribes plain files except
  `Defs.lean` (which the comparator challenge copies), so no file was converted.
* **Unused API lemmas.** Thirty-three non-pinned declarations are used nowhere in the project or in
  the two worktrees. They were kept: they are reviewed scaffold API or results stated for
  completeness, such as `droplet_ginibreQ_eq_predroplet`, the `Equilibrium/Basic`
  characterisations and `exists_isOrthonormalPolys_iff`. Among them, `setLIntegral_dA` is the
  lemma that `EdgeTheorem/Near` duplicates.
* **Documentation.** The blueprint documents (`blueprint/M01_Kernel.md`, `M01b`, `M03`, `M04`,
  `M06`, `M11`) describe the code as it was implemented, and still name the old locations of the
  `dA` API and the removed instances. README §3 (module table) does not list the new
  `Asymptotics.lean`.
* `scripts/lbuild` of this worktree was modified at 05:26 by someone other than this pass, to poll
  all build slots. The change is not part of the pass and was left uncommitted.
* No pinned statement, no docstring of a main theorem and nothing in `Defs.lean` changed. The
  statements are copied verbatim into `comparator/statements.lean`, and the regeneration leaves
  it unchanged.

### Declarations removed or moved

`scripts/check_statements.py 397d2d6 .` reports the 19 `REMOVED` lines marked "yes" below. A
declaration moved with an unchanged statement, or one whose statement still exists under the same
name in an imported module, is accepted by the script ("no").

| Declaration (before) | Reported | Now |
|---|---|---|
| `Kernel`: `sFinite_dA` (instance) | yes | inferred from `Kernel.isAddHaarMeasure_dA` |
| `Reduction`: `sFinite_dA` (local instance) | yes | inferred from `Kernel.isAddHaarMeasure_dA` |
| `Determinantal/Law`: `sigmaFinite_dA` (instance) | yes | inferred from `Kernel.isAddHaarMeasure_dA` |
| `Gaussian`: `isAddLeftInvariant_dA`, `isAddRightInvariant_dA` (instances) | yes | inferred from `Kernel.isAddHaarMeasure_dA` |
| `Equilibrium/Ginibre`: anonymous `NullSingletonClass dA`, `dA.IsOpenPosMeasure` | no (unnamed) | inferred from `Kernel.isAddHaarMeasure_dA` |
| `Gaussian`: `dA_lt_top` | yes | Mathlib `IsCompact.measure_lt_top` |
| `Reduction`: `lintegral_dA` | yes | `Kernel.lintegral_dA` (same statement up to the bound variable) |
| `Reduction`: `dA_ball`, `tendsto_radius`, `measurable_setLIntegral_ball` | no (same statement in `Gaussian`) | `Gaussian` |
| `Polarization`: `tendsto_log_pow_div_sqrt_natCast` | yes | `Asymptotics.tendsto_log_pow_div_sqrt` |
| `Polarization/Local`: `exists_pos_forall_le_of_isCompact` | yes | Mathlib `IsCompact.exists_forall_le'` |
| `Polarization/Partial`: `hasDerivAt_fst` | yes | Tau Ceti `TauCeti.hasDerivAt_slice_left` |
| `Bulk/Compare`: `lintegral_swap3` | yes | Tau Ceti `TauCeti.lintegral_lintegral_lintegral_rotate` |
| `Erfc`: `integral_Ioi_comp_add` | yes | Tau Ceti `TauCeti.integral_comp_add_right_Ioi` |
| `BV/Basic`: `exists_smooth_cutoff` | yes | Tau Ceti `IsCompact.exists_contDiff_cutoff_eventuallyEq_one` |
| `Determinantal/Andreief`: `integrable_det_mul_det`, `integral_det_mul_det` | yes | Tau Ceti `MeasureTheory.integrable_det_mul_det`, `MeasureTheory.integral_det_mul_det` |
| `Determinantal/Andreief`: `det_of_apply_eq_sum`, `det_mul_det_eq_sum`; `Determinantal/Algebra`: `sum_sum_sign_mul_prod` | yes | used only by the removed proof of Andreief's identity |
| `Gaussian`: `apply_eq_of_notMem_thickening` | yes | the general `apply_eq_of_support_subset_of_notMem_thickening` |
| `Printed`: `isAddHaarMeasure_dA` (instance) | no (moved) | `Kernel` |
| `Gaussian`: `setLIntegral_dA` | no (moved) | `Kernel` |
| `Bulk/Energy`: `ae_dA` | no (moved) | `Kernel` |
| `Bulk/Energy`: `apply_eq_of_support_subset_of_notMem_thickening` | no (moved) | `Gaussian` |
| `RiemannSum`: `tendsto_log_pow_div_sqrt` | no (moved) | `Asymptotics` (new file) |

New file: `CountingStatistics/Asymptotics.lean`. New imports:
- `RiemannSum`, `Polarization`: `CountingStatistics.Asymptotics`;
- `Erfc`: `TauCeti.MeasureTheory.Integral.IntegralEqImproper`;
- `Bulk/Compare`: `TauCeti.MeasureTheory.Integral.Prod.Basic`;
- `Polarization/Partial`: `TauCeti.Analysis.Calculus.FDeriv.Prod`;
- `Determinantal/Andreief`: `TauCeti.MeasureTheory.Integral.Determinant.Andreief`.

All four Tau Ceti modules are in the pinned Tau Ceti commit.
