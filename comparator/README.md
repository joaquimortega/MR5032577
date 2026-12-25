# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) is a trustworthy judge for Lean proofs
(`lake comparator`). For every theorem listed in `config.json` it checks that:
1. it is stated in `CSSolution` exactly as in `CSChallenge`, and every declaration used in the
   statements (here: the definitions of `CountingStatistics/Defs.lean`) coincides;
2. it uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`;
3. it is accepted by the Lean kernel.

## Files

| File | Role |
|---|---|
| `../CSChallenge.lean` | **The self-contained file with the main results.** It imports only `Mathlib`, contains every definition used in the statements (a verbatim copy of `CountingStatistics/Defs.lean`), and states the main theorems with `sorry`. Generated, do not edit. |
| `statements.lean` | The main statements: docstring, name, binders and statement copied verbatim from the project by `../scripts/extract_statements.py`, proof `by sorry`. |
| `../scripts/make_challenge.py` | Generates `CSChallenge.lean` and `config.json` from `Defs.lean` and `statements.lean`, after checking that every docstring + statement occurs verbatim in exactly one file of `CountingStatistics/`. |
| `../CSSolution.lean` | `import CountingStatistics`: the project proves the theorems with the same names (namespace `CS`). |
| `config.json` | The comparator configuration. |
| `last_run.log` | The log of the last run. |

The theorems, grouped as in `statements.lean`: the main theorems in the paper's own terms
(Theorem 1.1, Proposition 5.1, Corollary 5.8 with the orthonormal polynomials, the obstacle function
and the droplet defined from `Q`, and the kernel estimates (14)–(15), (17); Ginibre instance); the matrix model (1) and the law (3); the
variance formulas (8), (9); the weighted perimeter (24); Proposition 5.1, Theorem 1.1 and
Corollary 5.8 for a general bulk `U` and obstacle surrogate `Qc`; the obstacle function; the
equilibrium measure and the droplet; the orthonormal polynomials; the Ginibre ensemble; Section 4
(the closed form of p. 17, Lemma 4.2); the printed Lemmas 1.3, 1.4 are false; Section 6; Theorem
1.2 as printed is false; the corrected Theorem 1.2 for the dilated Ginibre ensembles, under the
hypotheses of Section 6, and for general `Q` with the hypotheses of the paper, with the two facts on
the kernel used in its proof.

## How to run

From the repository root (Lean `v4.37.0-rc2`, Mathlib and Tau Ceti as pinned in `lakefile.toml`):

```sh
python3 scripts/extract_statements.py      # comparator/statements.lean
python3 scripts/make_challenge.py          # CSChallenge.lean and comparator/config.json
COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config.json
```

`lake comparator` builds and exports `CSChallenge` and `CSSolution` inside a `bwrap` sandbox
(bubblewrap must be installed) and runs the Lean kernel on the export. Here `.lake/packages` is a
symlink to a shared prebuilt package directory outside the project, which would dangle inside the
sandbox; `scripts/bwrap-pkgs` is a wrapper for `bwrap` that adds a read-only bind of the symlink
target. Without such a symlink, plain `lake comparator --config comparator/config.json` suffices.

**Result (2026-12-25, with Theorem 1.2 for general `Q` proved): all 74 theorems accepted.** `last_run.log` ends with:

```
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```
