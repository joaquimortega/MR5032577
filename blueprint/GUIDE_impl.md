# Guide for implementation agents

You replace `sorry`s by proofs in the files assigned to you, following the module's blueprint
document `blueprint/Mxx_*.md`, which contains a detailed proof of every declaration. The
statements are **frozen** (pinned in `blueprint/README.md` §4, or present in the stub you start
from): you must not change them.

## Rules

1. **Work only in your worktree** (given in your task) and only on your assigned files. Commit
   there with messages ending in the two lines

       Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
       Claude-Session: https://claude.ai/code/session_01EGoLKyP5a4tvP4SfFCR29q

   Do not push, do not merge. **Stage files by name** (`git add CountingStatistics/…`,
   `git add blueprint/Mxx_….md`); never `git add -A` or `git add .`; never commit `literature`
   (a symlink to the paper) or anything under `fixed/`. **Scratch files** go in a private
   subdirectory of `/tmp/claude-1000/s/569030443773/scratchpad/` named after your task (the
   directory is shared by all agents); before each commit, `git diff` your files to check they
   contain only your changes.
2. **Statements are frozen.** Do not change any statement (name, hypotheses, conclusion) of a
   declaration that exists in the commit you start from.
   `python3 scripts/check_statements.py <start commit>` must report no change. Allowed:
   - adding new helper lemmas/definitions (in your files, `private` if only used locally,
     otherwise with a docstring), splitting a file (keep it importable from the root; report it);
   - `omit [...] in` / removing an unused *instance* argument (this only generalizes).
   If a frozen statement is false, unprovable as stated, or has an unused hypothesis that the
   linter flags, **stop working on it** and report it with a precise explanation
   (counterexample or the unused hypothesis); the coordinator decides. Never weaken a statement
   to make it provable.
3. **No `sorry` left in what you report as done, no `axiom`, no `admit`, no `native_decide`, no
   `set_option maxHeartbeats` above 800000 (prefer splitting the proof), no
   `set_option linter.* false`.**
4. **Linter warnings are fixed in the code, never suppressed.** `have _ := h`, `_h`-prefixed
   unused hypotheses and `set_option linter…` count as suppressions; so does "using" an
   unnecessary hypothesis in a dummy step. The project lints with the Mathlib standard set
   (`lakefile.toml`). Your files must build with no warnings other than
   `declaration uses 'sorry'` for declarations not assigned to you.
5. **Follow the blueprint.** If you deviate (a simpler route, a missing step, a wrong step),
   write a short note in the module doc, section "Implementation notes" (create it at the end),
   with the declaration name. If you find a mistake in the *paper* (not in the blueprint), add
   it there too, tagged "NOTEBOOK candidate".
6. **Mathlib first.** Search Mathlib (`grep -rn` in `.lake/packages/mathlib/Mathlib`, `exact?`,
   `apply?`, `simp?`, `rw?`) before proving a general fact yourself.
7. **Size.** Keep proofs readable: split anything over ~80 lines into named helper lemmas. Files
   ≤ 1200 lines. Lines ≤ 100 characters.
8. **Build** with `scripts/lbuild CountingStatistics.File` (only your files and their
   dependencies are rebuilt; the wrapper caps memory and limits concurrent builds — always use
   it). Never run `lake update`, `lake exe cache get` or `lake clean` (the package directory is
   shared). For quick experiments prefer small scratch files checked with `scripts/lbuild` on a
   scratch module inside your worktree (do not commit it), or `lake env lean <file>` sparingly.

## Final report

For each assigned declaration: proved / not proved (+ why). New helper declarations. Any
statement problem (rule 2). Implementation notes added. Last lines of the build output, and
`scripts/check_statements.py` output. Your final commit hash.
