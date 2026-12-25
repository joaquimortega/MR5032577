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

## Second part: EdgeTheorem, MatrixModel

Pass of December 2026 on the 16 files left out of the first part, now fully implemented:
`EdgeTheorem.lean`, `EdgeTheorem/*.lean` (8 files, M12e) and `MatrixModel.lean`,
`MatrixModel/*.lean` (6 files, M17). It used the criteria and method of the first part, and it
checked the duplicates between these files and the rest of the project. It started at commit
`dfd3aca` and ran on branch `qp/quality-pass-2`. The only Lean files it changed outside the 16
are `Ginibre/Basic.lean` and `GinibreEdge/Variance.lean`, to move a shared lemma down to their
common module, as the first part did with `Asymptotics.lean`. It also added short notes to the
blueprints and updated the M17 row of README §3. No pinned statement changed, and
`Defs.lean` was not touched.

The mechanical filters all pass on the final tree:

* `grep` finds no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint`,
  `have _ := h` or `_h` workaround in the files in scope. The one `fun t _ht` binder
  (`MatrixModel/Weyl`) is now `fun t _`.
* `scripts/lbuild CountingStatistics` gives 0 errors and 0 warnings (`Build completed
  successfully (21299 jobs).`). `MatrixModel` is now imported by `CountingStatistics.lean`, so
  this build covers all 16 files.
* Every file in scope has the copyright header and a module docstring, and all 16 are in the
  import closure of `CountingStatistics.lean`.
* No line is longer than 100 characters. No file is longer than 1500 lines; the longest in scope
  is `EdgeTheorem/Lemma61.lean`, at 819.
* The Mathlib environment linters (`#lint in CountingStatistics`, 14 linters) report
  0 errors in 1463 declarations (plus 825 automatically generated ones). At the start commit they
  reported 0 errors in 1469 declarations.
* `python3 scripts/check_binders.py CountingStatistics`: 0 binders to review.
* `python3 scripts/pinned_block.py` regenerates README §4 unchanged (93 statements).
* `python3 scripts/extract_statements.py && python3 scripts/make_challenge.py` regenerate
  `comparator/statements.lean`, `CSChallenge.lean` and `comparator/config.json` byte for byte
  (64 theorems). `scripts/lbuild CSChallenge` builds, with only the 64 intended `sorry` warnings.
* `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for both
  `CS.theorem12_corrected` and `CS.lintegral_charpoly_roots_matrixModel`.
* `scripts/check_statements.py dfd3aca .` reports no pinned statement. It lists only the
  11 helper declarations that were removed; the table below gives the reason for each one.

```
Quality pass (second part):
- Q1 Mathlib/Tau Ceti duplicates: changed — `injective_of_nodup_map` and
  `nodup_map_of_injective` (MatrixModel/Chart) are the two directions of Mathlib's
  `Fintype.nodup_map_univ_iff_injective` (found by `exact?`). They were removed; their five
  callers (Chart, Cover, Weyl) use the Mathlib lemma. The proof of `tendsto_sqrt_log_div`
  (EdgeTheorem/Profile, `√(log n / n) → 0`) re-derived `log n / n → 0` from the project's
  `log^k n / √n → 0` in 14 lines; it is now Mathlib's `Real.tendsto_pow_log_div_mul_add_atTop`
  plus `Tendsto.sqrt`. Profile no longer imports `Asymptotics.lean`; Lemma61, the one user of
  `tendsto_log_pow_div_sqrt` in scope, imports it.

  How the duplicates were found:
  - `exact?` (Mathlib and the 52 Tau Ceti modules imported anywhere in the project, project not
    imported, `maxHeartbeats 400000` per lemma) on all 356 theorem statements in scope at the
    start commit. 62 of them elaborate without the project. On those 62 it found the 2 hits
    above, 45 failures and 15 timeouts. The 15 timeouts were rerun at `maxHeartbeats 10^6`: no
    hit, and all 15 still time out.
  - The four helpers that Q5 created were checked afterwards. `exact?` fails, at
    `maxHeartbeats 10^6`, on the three library-only ones (`tendsto_mul_of_le_mul_le`,
    `tendsto_mul_sqrt_log_div_sqrt`, `inv_sqrt_mul_edgeFar_bound_eq`), with Tau Ceti's
    `Topology/Instances/ENNReal` also imported. The name grep finds none of the four. The closest
    library lemma is Tau Ceti's `ENNReal.tendsto_of_eventually_le_mul_and_le_mul`. It has a single
    factor `c_i → 1` (`f ≤ c g`, `g ≤ c f`), whereas `tendsto_edgeNear` has the form
    `λ_n X_n ≤ a Y_n ≤ μ_n X_n`.
  - Grep of the Mathlib sources and all 71 790 Tau Ceti sources, built or not, for the names of
    the 62 library-only helpers. It found Tau Ceti's `TauCeti.tendsto_of_le_add_of_le_add`
    (`Topology/Instances/ENNReal`), a sandwich around a constant `b`, whereas Profile's
    `tendsto_of_le_add_of_le_add` sandwiches a convergent sequence `b_n → B`. The other hits
    (private `norm_sub_sq_le` lemmas, a PDE `exists_bounds`) are unrelated statements.
  - Keyword search: uniform continuity, bounds and integrals over a period of periodic functions,
    `|e^{ix} - 1|`, Gaussian and exponential integrals on half-lines, `log n / n`, sandwich lemmas
    in `ℝ≥0∞`, `FinStrictUpper` sums, `Nodup`/`Injective`, null sets of non-injective tuples, Haar
    measures.

  Kept:
  - `tendsto_of_le_add_of_le_add` (Profile; see above) and `tendsto_of_eventually_close`
    (EdgeTheorem, the form "within `e` eventually, for every `e > 0`"), which do not follow
    directly from each other or from a library lemma.
  - `Periodic.exists_abs_sub_lt`, `Periodic.exists_bounds`, `lintegral_Ioc_eq_of_periodic`
    (Curve): uniform continuity, attained bounds and the integral over any period of a
    continuous periodic function. Mathlib gives the ingredients (`Periodic.compact_of_continuous`,
    `AddCircle.lintegral_preimage`, both used), not these statements. Tau Ceti's
    `Function.Periodic.exists_uniformContinuous_eq_comp_circleExp` factors through the circle
    instead.
  - the wrappers that fix the form used by the callers: `norm_exp_ofReal_mul_I_sub_one` (Curve,
    `2 |sin(x/2)|` from Mathlib's `Complex.norm_exp_I_mul_ofReal_sub_one`) and
    `volume_ker_eq_zero` (Cover, Mathlib's `Measure.addHaar_submodule` for a kernel with a
    witness).
  - `measurable_corrKernel` (EdgeTheorem): Kernel's `continuous_corrKernel` needs a continuous
    `Q`, while Theorem 1.2 assumes `Q` measurable.
- Q2 project duplicates: changed —
  - `lintegral_dA_restrict` (EdgeTheorem/Near) is Kernel's `setLIntegral_dA` with its arguments
    swapped. It was removed, and `edgeNear_eq_lintegral` uses `setLIntegral_dA`.
  - `qLap_ginibre_dilate` (EdgeTheorem/Disc) is, statement for statement,
    `qLap_dilatedGinibre` (GinibreEdge/Variance, `ΔQ_R = 1/R²` for `Q_R = |z|²/R²`). Importing
    GinibreEdge into Disc would pull in Printed and the Poisson toolbox, so the lemma moved down
    to `Ginibre/Basic.lean`, next to `qLap_ginibreQ`, with its statement and proof unchanged. Disc
    and GinibreEdge/Variance both import it from there, and Disc's copy was removed.
  - The H4 block of `MatrixModel/Normalization.lean` (`norm_sub_sq_le`, `prod_norm_sub_sq_le`,
    `mul_weight_le_of_growth`, `exists_bound_mul_weight`, `lintegral_mul_weight_lt_top`,
    `lintegral_jointDensity_lt_top`, 177 lines) proved `Z_n < ∞` under continuity and the growth
    condition (2). That is the second half of the pinned `lintegral_jointDensity_pos_lt_top`
    (OrthoPolys, M14), under the same hypotheses. Its weight bounds were variants of
    `weight_le_rpow` and `exists_one_add_norm_pow_mul_weight_le` (OrthoPolys/Moments). The block
    was removed. The pinned `matrixModelZ_lt_top` uses
    `(lintegral_jointDensity_pos_lt_top hQ hgrowth n).2`, and `MatrixModel.lean` imports
    `CountingStatistics.OrthoPolys` (no cycle: OrthoPolys imports no MatrixModel file). README §3
    now lists M14 among the dependencies of M17. H3, `lintegral_jointDensity_pos`, was kept: it
    needs only `Measurable Q`, and the pinned `matrixModelZ_pos` uses it.
  - `sum_finStrictUpper_eq_sum_Ioi` (MatrixModel/Jacobian) repeated, line for line in additive
    form, the proof of `prod_finStrictUpper_eq_prod_Ioi`. It is now generated from the latter by
    `attribute [to_additive …]`, a separate command, so the statement text of
    `prod_finStrictUpper_eq_prod_Ioi` is unchanged.
  - `dA` API: the scope had no other local copy of `isAddHaarMeasure_dA`, `setLIntegral_dA`,
    `ae_dA` or `dA_ball`, and no local `dA` instance. Two inline `rw [dA, …]` proofs went: the
    one in H4 (integrability, i.e. `integrable_dA_iff`) with the block, and the one in H3
    (`dA^{⊗n}(univ) ≠ 0`), which is now `isOpen_univ.measure_pos`, from the Haar instance. The
    one remaining use of the definition of `dA`, `volume_pi_eq_smul_pi_dA` (Weyl,
    `volume = π^n dA^{⊗n}` on `ℂⁿ`), is not in Kernel's API and is used only here. It was kept.
  - `tendsto_log_pow_div_sqrt`: no local copy (the copy that part 1 found in the M12e worktree was
    removed before the merge).

  How they were found: name collisions and identical conclusions (up to the names of variables)
  between the 400 declarations in scope and the 993 of the rest of the project, and within the
  scope. The search also listed the in-scope statements that use only notions of other modules
  (`jointDensity`, `weight`, `corrKernel`, `edgeProfile`, `qLap`, `dA`, `linearStatistic`) and
  grepped those notions' home modules.

  Kept (examined): `edgeProfile_nonneg`, `continuous_edgeProfile` (EdgeTheorem; EdgeIntegrals and
  GinibreEdge have neither), `exists_perm_of_map_eq`, `measurable_jointDensity`,
  `card_filter_map_eq_linearStatistic`, `linearStatistic_indicator_nonneg` (Normalization; not
  elsewhere), `measurable_linearStatistic_indicator` (Normalization; GinibreEdge/Variance proves
  the same fact inline, `hX`, and does not import MatrixModel), `measurable_lintegral_kernel`
  (Near: only joint measurability of `K`, for `volume`; Kernel's inline version needs
  `IsReproducingFamily` and `dA`), the theorem `sigmaFinite_normalMatrixVolume` with its
  one-line instance (Cover; the statement is frozen), the two near-identical
  `lintegral_Ioo_ofReal_eq` / `lintegral_Icc_ofReal_eq` and the mirror pairs
  `lintegral_exp_neg_Iio` / `…_Ioi`, `lintegral_bound_eta` / `…_xi`, `lintegral_strip_xi` /
  `…_eta` (Profile; mirror-image forms used by different callers).
  `CS.EdgeGeometry.continuous_qLap` and `CS.Reduction.continuous_qLap` share a name in different
  namespaces, with different statements.
- Q3 hypotheses: checked — no unused hypothesis in the code of the start commit. One implied
  hypothesis was dropped from a helper created by this pass (below).
  - Binders: the unused-variables linter (with `analyzeTactics`) and `#lint`'s
    `unusedArguments` report no unused hypothesis.
  - Hypotheses under `∀`/`→` inside conclusions: the mutation test of the first part, run at
    `cc740c3`, after the Q5 splits, so that it covers the new helpers. Of the later commits, only
    one touches a mutated proof: the last line of `lemma63` lost an argument, and that line comes
    after the lines where the mutated premises are used. The part-1 script generated 45
    mutations in 7 files. One is spurious: an arrow inside a type, in
    `exists_eigenvalue_enumeration`.
    The other 44 are premises of 17 helpers. The script cannot parse three premises: the two
    premises inside the conjunction of `edgePoint_mem_edgeDilation` (Tube), and the premise
    `Measurable (…) →` of `exists_setLIntegral_patch_eq` (Weyl). They were mutated by hand.
    Every one of the 47 mutated proofs breaks, each with an error on the `True` hypothesis.
    Method fix: the first part replaced a bounded quantifier `∀ n ≥ n₀,` by `∀ n, True →`, which
    leaves the type of `n` to inference. Here it was replaced by
    `∀ n, (fun _ => True) (n ≥ n₀) →`, which keeps `n : ℕ`. With the old form, 2 of the 50
    part-1 mutations failed to elaborate rather than to prove: `exists_radius_of_isCompact`
    (Ginibre/Estimates) and `exists_lintegral_exp_neg_sub_obstacle_le` (Reduction). Both were
    rerun with the typed form; both proofs still break, so the part-1 conclusion stands.
  - Hypotheses implied by others (part 1's list, plus `0 < log n`, `1 < n`, `2 ≤ n` against
    `0 < n`, `1 ≤ n`; the search now also matches primed names such as `hE'`, and was checked on
    planted pairs): one hit, in a helper created by this pass. `inv_sqrt_mul_edgeFar_bound_eq`
    took both `0 < n` and `0 < log n`; `0 < n` was dropped. There are no other hits among the
    non-pinned statements in scope.
  - Pinned statements (report only): the one premise in the conclusion of an in-scope pinned
    statement, `Measurable (…) →` in `exists_lintegral_normalMatrixVolume_eq`, breaks the proof
    when mutated. No candidate.
- Q4 section variables: checked, no change — the `variable` lines of the scope
  (`{Q S ν γ L φ τ K}` in EdgeTheorem, `{n : ℕ}` in MatrixModel) are fine: the linter
  `unusedSectionVars` and `#lint unusedArguments` are silent. No new `variable` was introduced,
  for the reasons given in part 1.
- Q5 proofs: changed — two helper proofs exceeded 100 lines and were split:
  - `lemma63` (Lemma63, 135 → 92 lines): `edgeFar_le_of_le` (a pointwise bound of the integrand
    gives `edgeFar ≤ K₀ c⁻² · 4/(m r)`, the product of three one-dimensional integrals) and
    `inv_sqrt_mul_edgeFar_bound_eq` (the arithmetic `n^{-1/2} · 4/(m √(log n / n)) = 4/m ·
    (log n)^{-1/2}`).
  - `tendsto_edgeNear` (EdgeTheorem, 116 → 67 lines): `tendsto_mul_of_le_mul_le` (a sandwich
    `λ_n X_n ≤ a Y_n ≤ μ_n X_n` with `λ_n, μ_n → 1` in `ℝ≥0∞`) and
    `tendsto_mul_sqrt_log_div_sqrt` (`E √(log n) / √(n a₀) → 0`).
  No declaration in scope now exceeds 100 lines, docstring included. The longest are
  `tendsto_edgeX` (95), `lemma63` (92) and `edgeClose_bounds` (91). 20 declarations in scope have
  51–100 lines.
```

### Not applied, and notes

* **Docstrings.** 91 declarations in scope have no docstring, against 57 in the rest of the
  project. Most are one-line API lemmas (`IsEdgeParam.differentiable`, `toMatrix_add`, …).
  `#lint` (`docBlame` covers definitions only) does not flag them, and no filter requires them;
  `tendsto_sqrt_log_div` received one.
* **Documentation.** The blueprints M01, M01b, M03, M04, M04a, M05, M06, M10, M11 and M16 still
  gave the old locations of the `dA` API, the removed instances and the merged
  `tendsto_log_pow_div_sqrt`. Each now opens with a short "Quality pass" note pointing to
  `Kernel.lean` / `Asymptotics.lean`. M12 and M17 got the same kind of note for this part's
  removals. The bodies of the documents were not rewritten.

### Declarations removed or moved (second part)

`scripts/check_statements.py dfd3aca .` reports the 11 `REMOVED` lines marked "yes" below.

| Declaration (before) | Reported | Now |
|---|---|---|
| `EdgeTheorem/Near`: `lintegral_dA_restrict` | yes | `Kernel.setLIntegral_dA` (arguments swapped) |
| `EdgeTheorem/Disc`: `qLap_ginibre_dilate` | yes | `qLap_dilatedGinibre`, same statement |
| `GinibreEdge/Variance`: `qLap_dilatedGinibre` | no (moved) | `Ginibre/Basic` |
| `MatrixModel/Chart`: `injective_of_nodup_map`, `nodup_map_of_injective` | yes | Mathlib `Fintype.nodup_map_univ_iff_injective` (`.1`, `.2`) |
| `MatrixModel/Jacobian`: `sum_finStrictUpper_eq_sum_Ioi` | yes | still exists, generated by `to_additive` from `prod_finStrictUpper_eq_prod_Ioi` |
| `MatrixModel/Normalization`: `lintegral_jointDensity_lt_top` | yes | OrthoPolys `lintegral_jointDensity_pos_lt_top` (pinned), `.2` |
| `MatrixModel/Normalization`: `norm_sub_sq_le`, `prod_norm_sub_sq_le`, `mul_weight_le_of_growth`, `exists_bound_mul_weight`, `lintegral_mul_weight_lt_top` | yes | used only by the removed `lintegral_jointDensity_lt_top` |

New helpers (Q5): `edgeFar_le_of_le`, `inv_sqrt_mul_edgeFar_bound_eq` (`EdgeTheorem/Lemma63`),
`tendsto_mul_of_le_mul_le`, `tendsto_mul_sqrt_log_div_sqrt` (`EdgeTheorem.lean`).

New imports:
- `MatrixModel.lean`: `CountingStatistics.OrthoPolys`;
- `EdgeTheorem/Lemma61`: `CountingStatistics.Asymptotics`, moved from `EdgeTheorem/Profile`.

Removed imports: `MatrixModel/Normalization`: `TauCeti.MeasureTheory.Integral.Pi`,
`TauCeti.Algebra.BigOperators.Fin` (used only by H4).

## Third part: Edge (M19, M20)

Independent pass over `Edge/` and `Edge/Chart/` (`reviews/rv24_quality_edge.md`). Applied:
* **One copy of four long proofs** that `Edge/` shared with `BulkKernel/`: the general statement is in
  `BulkKernel/` and the bulk one is derived from it (`exists_decayWeight_real`,
  `exists_integral_decay_le_uniform`, `exists_isSmoothMinorant_closedBall`,
  `Edge.exists_frostmanMean_sub_le_obstacle`). About 600 lines less.
* Lemmas that are in Mathlib or Tau Ceti replaced by them (C1–C5, C7, A5), one Cauchy–Schwarz inequality
  and one set of lemmas on `eexp` instead of several; unused lemmas removed.
* All the `have _x := …` that only silenced the linter of unused variables removed, with the unused
  hypotheses.

Not applied: splitting the remaining proofs of more than 100 lines (table F of rv24), and the common
construction in the two files `PolyDbar.lean` (B5). No statement of the first two parts changed;
`degree_kernelPoly_lt` moved to `BulkKernel/KernelPoly.lean`.
