#!/usr/bin/env bash
# Squash-merge a task branch into main after checks.
# Usage: scripts/merge_impl.sh <task-name> "<commit message>" [branch-prefix]
#   (branch <prefix>/<task-name>, worktree ../wt-cs/<task-name>; default prefix: impl)
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"; cd "$root"
t="$1"; msg="$2"; prefix="${3:-impl}"
echo "== files changed:"; git diff --stat main...$prefix/$t | tail -n +1
if git diff --name-only main...$prefix/$t | grep -qE '^(literature|fixed)'; then
  echo "REFUSED: branch touches literature/ or fixed/"; exit 1; fi
git merge -q --squash $prefix/$t
git commit -q -m "$msg

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01EGoLKyP5a4tvP4SfFCR29q"
[ -f literature/2026JLMS.pdf ] || { echo "LITERATURE MISSING"; exit 1; }
scripts/lbuild CountingStatistics 2>&1 | grep -v "declaration uses .sorry." | grep -iE "warning|error" | head -5 || true
scripts/lbuild CountingStatistics 2>&1 | tail -1
if git rev-parse -q --verify scaffold-reviewed >/dev/null; then python3 scripts/check_statements.py scaffold-reviewed . | tail -1; fi
python3 scripts/check_binders.py CountingStatistics | tail -1
git worktree remove --force ../wt-cs/$t && git branch -D $prefix/$t >/dev/null
echo "remaining sorries: $(grep -rw --include=*.lean -c sorry CountingStatistics | awk -F: '{s+=$2} END {print s}')"
