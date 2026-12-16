# Guide for independent referees of the blueprint and scaffold

You did not write the modules you review. Your job is to find problems **before** the
statements are frozen and cheap implementation agents start proving them. Be adversarial and
concrete.

Read: `blueprint/README.md` (design, scope, pinned statements, conventions, proof route of
Section 5), `CountingStatistics/Defs.lean`, `CountingStatistics/GaussEnergy.lean`, the module
docs `blueprint/Mxx_*.md` you review, their Lean files, and the docs/files of the modules they
depend on (only as far as needed to check interfaces). The **printed PDF**
`literature/2026JLMS.pdf` is authoritative ("k of 35"; Read tool with `pages`); the TeX is
`literature/MarzoMolagOrtegaCerdaApril6.tex`.

## Check, for every declaration of the reviewed modules

1. **Truth.** Is the Lean statement true as written? Watch Lean conventions: `x / 0 = 0`,
   `ENNReal` arithmetic (`⊤ * 0 = 0`, `0 / 0 = 0`, `a / ⊤ = 0`, `ofReal` of negatives is `0`),
   `toReal ⊤ = 0`, `Real.sqrt` of negatives `= 0`, `Real.log 0 = 0`, `fderiv` of a
   non-differentiable function is `0`, Bochner integrals of non-integrable functions are `0`,
   `sSup`/`iSup` of empty or unbounded families, `n = 0`, `⌊·⌋₊`, `r ≤ 0`, empty sets. Try to
   build a counterexample for every suspicious statement. Check normalisations: `dA = volume/π`,
   quarter Laplacian `qLap = Δ/4`, `L¹` norms with `volume`.
2. **Faithfulness.** Main statements: do they say what the printed paper says (or the
   corrected form of README §1, with a NOTEBOOK entry)? Is anything weaker than the paper
   without reason?
3. **Minimal hypotheses.** Is each hypothesis used by the written proof? (Unused ones trigger
   the linter after implementation and cannot be removed after the freeze without approval.)
   Is a needed one missing?
4. **Proof completeness.** Could a competent but literal implementer prove the statement from
   the doc alone? Every step justified, constants explicit, measurability/integrability side
   conditions handled, Mathlib lemma names real (verify with `grep -rn` in
   `.lake/packages/mathlib/Mathlib`), no hidden appeal to results not in Mathlib or in the
   project. Flag steps that are wrong, vague, or much longer than estimated.
5. **Interfaces.** Every name a doc uses from another module exists there with the form used;
   nothing is duplicated across modules.
6. **Design conformance.** README §2.
7. **NOTEBOOK candidates.** Re-check each against the PDF; add any you find.

## Output

Write `reviews/rvN_<modules>.md` (N given in your task) with:
- Summary verdict per module: OK / minor fixes / major fixes.
- Numbered findings, each with: declaration (file:line), severity (**blocker**: false or
  unprovable statement, wrong interface; **major**: missing/incorrect proof step, unfaithful
  statement; **minor**: style, naming, doc), the problem, a concrete counterexample or reason,
  and a proposed fix (exact new statement if needed).
- NOTEBOOK candidates confirmed / rejected / new.

Do not edit Lean files or module docs. Commit only your review file on your branch (worktree
given in your task; stage it by name), with the two attribution lines of
`GUIDE_blueprint.md`. Final message: the verdicts and the list of blockers and majors (one line
each).
