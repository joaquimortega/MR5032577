# Guide for blueprint authors (one agent per group of modules)

You write, for each module assigned to you, (1) a blueprint document `blueprint/Mxx_Name.md` and
(2) a Lean scaffold (all statements, proofs `sorry`) that compiles. Implementation agents (cheaper
models) will later prove every `sorry` from your document alone, so the document must be
**complete and detailed**: every step, every estimate with its constant, every case distinction,
every Mathlib lemma you expect to use (with its exact name, checked).

Read first: `blueprint/README.md` (design, binding: scope, conventions, pinned statements, the
proof route of Section 5), `CountingStatistics/Defs.lean` and `CountingStatistics/GaussEnergy.lean`
(definitions), `NOTEBOOK.md` (draft list of known problems of the paper), and the relevant pages
of the paper: the printed PDF `literature/2026JLMS.pdf` (35 pages, authoritative; Read tool with
`pages: "21-27"`; formulas must be read from the page images) and the TeX
`literature/MarzoMolagOrtegaCerdaApril6.tex` (close to the print, for searching).

## Where you work

You work in your own git worktree (given in your task); run every command there. Commit your work
on your branch there (`git add <your files by name>`; `git commit`), with the message ending in
the two lines

    Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
    Claude-Session: https://claude.ai/code/session_01EGoLKyP5a4tvP4SfFCR29q

Do not push. Never `git add -A` or `git add .`; never commit `literature` (a symlink) or anything
under `fixed/`. Do not edit files owned by other modules, `Defs.lean`, `GaussEnergy.lean`,
`blueprint/README.md` or `CountingStatistics.lean` (write proposed changes in your doc, section
"Requests"). Scratch files go in a private subdirectory of
`/tmp/claude-1000/s/569030443773/scratchpad/` named after your task.

Build single files with `scripts/lbuild CountingStatistics.File` (module name; the wrapper caps
memory and limits concurrent builds — always use it, never bare `lake build`). Mathlib is
prebuilt and shared with other projects: never run `lake update`, `lake exe cache get` or
`lake clean`. For quick experiments: `scripts/lbuild` a scratch module, or
`lake env lean <file>` on a small file (keep these rare: they are not memory-capped).

## The document `Mxx_Name.md`

1. Header: paper pages; **Depends on** (module → Lean names used); **Provides** (Lean names
   used by others).
2. Overview: what is proved, how it differs from the paper (route changes are NOTEBOOK items).
3. Detailed proofs, numbered, one subsection per Lean declaration (or group), each starting with
   the Lean name. Write the mathematics fully: quantifiers, all constants explicit or with their
   dependencies, the exact Mathlib lemmas (verify names with `grep -rn` in
   `.lake/packages/mathlib/Mathlib`), measurability and integrability side conditions,
   `ℝ≥0∞` vs `ℝ` conversions, `dA` vs `volume` (factor `π`). Where the paper says "clearly",
   "the reader may verify", do the computation. Split long proofs into named helper lemmas
   (≤ ~60 lines of Lean each, by your estimate) and state each helper in the scaffold.
4. **Lean statements**: a verbatim copy of your scaffold files' statements (with docstrings).
5. **NOTEBOOK candidates**: every mistake, typo, gap, unclear step, or simplification you found
   in your pages, with page, printed form, correction, and justification (a counterexample or a
   computation for errors). Verify each against the PDF.
6. **Requests**: anything you need from another module that is not in the README's plan.

## The scaffold

- Files as in README §3, copyright header as in `Defs.lean`, a module docstring; namespace
  `CS`; plain `import` lines (not `module`).
- Every declaration of your document: definitions implemented (not `sorry`), theorems and lemmas
  with `sorry` proofs. Statements must be **true** (mind Lean conventions: `ℝ≥0∞` arithmetic,
  `⊤ * 0 = 0`, `x / 0 = 0`, `Real.sqrt` of negatives is `0`, `Real.log 0 = 0`, `Real.log` of
  negatives, junk values of `fderiv` and of Bochner integrals of non-integrable functions,
  `n = 0`, `⌊·⌋₊`, empty sets, `r ≤ 0`), **faithful to the printed paper** (or to the corrected
  form, with a NOTEBOOK entry), with **minimal hypotheses** (each hypothesis must be needed by
  the proof you wrote; the unused-variables linter flags the others and statements are frozen
  after review).
- The pinned statements of README §4 use exactly the pinned names and forms. If you find a pinned
  statement false or unprovable, stop and report it (do not silently change it).
- `scripts/lbuild` of your files must succeed with only `declaration uses 'sorry'` warnings (fix
  every other linter warning by changing the code, never with `set_option`).
- You may (and are encouraged to) prove short lemmas right away instead of leaving `sorry`.

## Final report (your last message)

List: files written; main declarations (name + one line); open issues; NOTEBOOK candidates (one
line each); requests to other modules; whether everything compiles (paste the last lines of the
build output); your commit hash.
