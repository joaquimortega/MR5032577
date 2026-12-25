Verdict: ACCEPT the Lean statements (no error, no hidden hypothesis found); DO NOT PUBLISH YET: `formalization.yaml` is stale and contradicts the new theorems, the comparator claims are not re-run, and private-repository traces must be removed.

# rv19: final review of M18 (`hE` removed), 25 Dec 2026

Marks: [R] read by the reviewer, [C] result of a command (`diff`, `grep`, `ls`, a script), [I] inferred.
No Lean was run by the reviewer. The proofs in `BulkKernel/` and `Foundations/` were not read line by line.

## Errors

**E1. `formalization.yaml` was not updated and is now false.** [C: identical to the original; R]
- Lines 27–28, 64–65, 76, 85, 124, 136–137: (14)–(15), (17) "assumed", Theorem 1.1, Prop. 5.1, Cor. 5.8 "proved under the kernel estimates".
- Lines 151–190: the four `*_droplet` theorems list (14)–(15) and (17) as "a hypothesis of the theorem". (The entries of the versions for general `U`, `Qc` are still right.)
- Lines 140–143: "Not formalized: the kernel asymptotics themselves (Berman, Ameur–Hedenmalm–Makarov, …)" and "`S_Q ⊆ {Q̌ = Q}` for general `Q`". Both are now proved in the bulk (`kernelEstimates_droplet`, `droplet_subset_predroplet`).
- Lines 652–653: the kernel estimates "as hypotheses".
- Missing: the entries of `kernelEstimates_droplet`, `droplet_subset_predroplet`, `prop51_printed_false_droplet`; Opus 5.6 (line 623); rv18, rv19 (lines 628, 685).
- Lines 143–146: old counts (see S1).

## Should fix

**S1. Counts and check results that describe the old tree.** [C]
- `README.md:76`, `comparator/README.md:47`: "64 theorems accepted". `config.json` now has 67. `last_run.log` is of 17 Dec, with the old statements of the four theorems. Until the comparator is re-run, the claim is false for this tree.
- `README.md:115–116`: "26,000 lines in 76 files", "1463 declarations", "`#lint` 0 errors", "no warnings". Now 32,905 lines in 104 files (with `CountingStatistics.lean`). I found no new `#lint` run.
- The full build was still running at 17:00 (`scratch/fullbuild.log`, step 21641 of 21767), with no error or warning so far.

**S2. Private repository and local data in files that could be committed.** [C]
- `blueprint/M18_BulkKernel.md:18`: "AnalysisToolkit is private and this repository is public".
- `reviews/rv18_M18_BulkKernel.md:42`: "private AnalysisToolkit code".
- `STATE.md`: private repository, its commit, local paths. It says "never commit", but `.gitignore` does not list it.
- `scripts/setup_packages.sh:7–8, 32`: local paths and the URL of the private repository; `scripts/check_names.py:8, 31, 51`: its name. These and the other new scripts, and `scripts/__pycache__/`, are not in the original and not ignored.
- `Foundations/WirtingerDefs.lean:26–27`, `Foundations/WirtingerIntegration.lean:15`: references to modules `AnalysisToolkit.Complex.*`, which do not exist here (dead references). The namespace `AnalysisToolkit` itself is harmless.
- The provenance headers of `Foundations/` name files of the formalizations of other papers (MR1340337, MR1655834, MR1949832, MR2218984, …). Not checked: whether those repositories are public. The owner should decide.
- No private e-mail address found. `scripts/set_identity.sh:8` has a GitHub no-reply address.

**S3. `Defs.lean:186` (copied to `CSChallenge.lean:188`), `formalization.yaml:668`: the wording on `d` no longer fits.** [R, I]
"some `d > 0` in place of `d_K`, a weaker hypothesis" was a remark in favour of the theorem when (17) was assumed. (17) is now a conclusion, where weaker means less. It is not a real loss: `min(d,x) ≥ (d/d_K) min(d_K,x)` for `d ≤ d_K < ∞`, so the two forms agree after changing `ε`. Say that. The same holds for `n ≥ n₀` in (17), which the paper does not have: a larger `C` covers the finitely many `n ≥ 1` (my argument on paper, not in Lean).

## Nits

- N1. `blueprint/README.md:715`: "M18 `BulkKernel.lean`" does not exist; the file is `BulkKernel/Main.lean`. [C]
- N2. `blueprint/README.md:48`: "Theorem 1.1 | proved from the kernel estimates" is right for `theorem11`; add that they are now proved for `S̊_Q`. [R]
- N3. `NOTEBOOK.md`, N-26 (a): "No regularity of `Q̌` is needed": the proof uses that `Q̌` is upper semicontinuous and locally bounded (`Minorant.lean:39–42`). Say "beyond upper semicontinuity". [R]
- N4. M18 §11 omits a difference: Lean uses the weight `½ log(1+|z|²)` in §3 (`PolyDbar.lean:103, 131`), the document uses `log(1+|z|²)`. [C]
- N5. rv18 cites `scratch/Statements.lean`, which is git-ignored. [C]
- N6. `README.md:126` and the module table do not list rv19.

## 1. Statements: OK [R]

- `kernelEstimates_droplet` has four hypotheses: `Q` of class `C²`, growth (2), `Q` real analytic on `interior (droplet Q)`, `qLap Q > 0` there. This is weaker than the paper (`ΔQ > 0` on `S_Q`). No instance argument, no `Fact`, no hypothesis on kernels or on the obstacle function.
- `kernelEstimates_of_subset_predroplet`: the same for any open `U ⊆ predroplet Q`; `hUQ` is discharged by `droplet_subset_predroplet` (continuity and (2) only).
- `Final.lean`: `prop51_droplet`, `theorem11_droplet`, `theorem11_hausdorff_droplet`, `cor58_droplet` keep their conclusions and have exactly these hypotheses on `Q`, plus those on `L`, `A`, `f`.
- Not vacuous: the Ginibre ensemble satisfies the hypotheses (`theorem11_droplet_ginibre`). If `interior (droplet Q)` is empty the statement is trivial, as in the paper.
- No junk value enters: under continuity and (2), `orthoPolys` is a true orthonormal system for every `n` (`OrthoPolys.lean:204`), `obstacle` is the finite envelope (`Obstacle/Basic.lean:260`), and `equilibriumMeasure` is the unique minimiser (by its docstring; the proof was not re-read).
- `KernelEstimates` against the TeX source of the paper:
  - `corrKernel`, `polB0`, `polB1` (`½ ∂∂ log B₀`), `firstOrderKernel` (exponent `n(Q(z,w̄) − Q(z)/2 − Q(w)/2)`) and `qLap = Δ/4` agree with the paper.
  - (14): for each compact `L` there are `ε`, `Q₂`, `C`, `n₀`, then all `n ≥ n₀`, `w ∈ L`, `|z − w| < ε`. This is the uniformity of the paper; "`w ∈ L`" makes explicit what the paper omits (N-26).
  - `Q₂` is not free: `{z : |z − w| < ε} × {w̄}` is connected, lies in `V` and contains `(w, w̄)`, so the values used are those of the true polarization. [I]
  - (17): `C, ε, d` depend on `L`, uniform in `w ∈ L` and in all `z ∈ ℂ`, with the true `Q̌`. See S3 for `d` and `n₀`.

## 2. Changes from the original [C]

Definitions: none changed (`Defs.lean` differs only in one docstring paragraph; its body is verbatim in `CSChallenge.lean`). `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are identical. All other changes:
- `hE` removed from the four theorems of `Final.lean`; their proofs pass `kernelEstimates_droplet`.
- New theorem `prop51_printed_false_droplet` (`Final.lean`).
- `theorem11_droplet_ginibre`: same statement; its proof now goes through `kernelEstimates_droplet`, not through the direct Ginibre proof.
- Docstrings in `Final.lean`, `Canonical.lean`, `Defs.lean`; one import in `Final.lean` and one in `CountingStatistics.lean`.
- `comparator/config.json`, `comparator/statements.lean`, `CSChallenge.lean`: three more theorems, `hE` removed.
- `scripts/extract_statements.py`, `scripts/pinned_block.py`: the new names. New scripts: see S2.
- New: `BulkKernel/` (18 files), `Foundations/` (9 files), M18, rv18, `STATE.md`. Docs: `README.md`, `NOTEBOOK.md`, `blueprint/README.md`, `comparator/README.md`.

## 3. Forbidden constructs: none [C]

`grep` over `BulkKernel/` and `Foundations/` for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `csimp`, `opaque`, `set_option`, `instance`, `attribute`, `notation`, `infix`, `macro`, `elab`, `syntax`: no use. The axioms of the main theorems are reported in `STATE.md` as the three standard ones; I did not re-run `#print axioms`.

## 4. The chain: OK at the level of statements [R]

`Main.lean` discharges every hypothesis of the theorems it uses:
- §1 `droplet_subset_predroplet`: `Q` continuous, (2).
- §2 `exists_isSmoothMinorant`: gives, for `n ≥ n₀`, `Φ` with `IsSmoothMinorant Q L c B n Φ` and `Q̌ ≤ Φ`; `c`, `B` do not depend on `n`. This supplies `hmin` in §§3, 6, 7, 8.
- §3 `exists_polynomial_dbar` (`q.degree < n`, bound `2e^{2B}/(cn)`), from Hörmander's theorem with `0 < Λ ≤ ∂∂̄ψ`, `ddbar = ¼Δ`.
- §4 `exists_norm_sq_mul_weight_le`; §5 `exists_local_reproducing` (error `C/(n√n)`).
- §6 `exists_norm_corrKernel_sub_firstOrder_le`: `L ⊂ L₁ ⊂ L₂ ⊂ U` from `hnest`, polarization over `L₁`, minorant over `L₂`.
- §7 `exists_integral_decay_le`: `A₀`, `C` are chosen before `ε`, `A`, `θ`, so the choice of a small `ε` is not circular.
- §8 `exists_norm_corrKernel_le_offdiag`, with the true `Q̌`. I read the proof of `norm_sq_eval_le_exp_obstacle` (`OffDiag.lean:83–187`): the competitor is admissible, and it is the one described in M18 §11.
- §9 `exists_polarization` (I read most of the proof): from Tau Ceti's complexification theorem.

No suspicious statement found. `IsSmoothMinorant` and `IsDecayExponent` are internal, and both have existence theorems, so they are not vacuous.

## 5. Other documentation claims: OK [R]

- `README.md:11–17` and its table, `blueprint/README.md`, `comparator/README.md`: Theorem 1.2 for general `Q` is still stated as conditional on the corrected Lemmas 1.3, 1.4, the localization and the geometry. No overclaim.
- `NOTEBOOK.md` N-12, N-26 (except N3), M18 §11 (except N4): agree with the Lean statements.

## Not checked

The proofs not named above; whether the full build finishes; `#lint`; the comparator; whether the source repositories of `Foundations/` are public.
