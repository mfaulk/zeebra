#!/usr/bin/env bash
# #1040 step 1: the retained #940 parallel-symbolic branch against current sigf4.
#
#   port_cost.sh [BRANCH] [MAIN] [SCRATCH_WORKTREE]
#
# Prints the branch's own change since its fork point, what main changed under the files it
# touches, which of the names its module uses main still has, and, when a scratch worktree is
# given, the outcome of a trial merge there (aborted afterwards). Counts only; nothing is timed.
set -euo pipefail
B=${1:-origin/feat/940-parallel-symbolic}
M=${2:-origin/main}
SCRATCH=${3:-}
cd "$(git rev-parse --show-toplevel)"
base=$(git merge-base "$M" "$B")
lines() { git show "$1:$2" 2>/dev/null | wc -l | tr -d ' '; }

echo "fork point  $(git log -1 --format='%h %ad' --date=short "$base")"
echo "branch tip  $(git log -1 --format='%h %ad' --date=short "$B")"
echo "main        $(git log -1 --format='%h %ad' --date=short "$M")"
echo "commits since the fork: branch $(git rev-list --count "$base..$B"), main $(git rev-list --count "$base..$M"), main in sigf4 $(git rev-list --count "$base..$M" -- src/grobner/sigf4)"
echo
echo "== the branch's own change under src/ and examples/ (added, removed)"
git diff --numstat "$base" "$B" -- src examples | sort -rn
git diff --numstat "$base" "$B" -- src examples |
  awk '{a += $1; r += $2} END {printf "total: %d added, %d removed, %d net\n", a, r, a - r}'
git diff --numstat "$base" "$B" -- src examples | grep -v _tests.rs |
  awk '{a += $1; r += $2} END {printf "without its tests: %d added, %d removed, %d net\n", a, r, a - r}'
echo
echo "== main's change to the existing files the branch edits (added/removed; lines at fork -> now)"
for f in $(git diff --name-only --diff-filter=M "$base" "$B" -- src); do
  printf '%s  %s  %s -> %s\n' "$f" "$(git diff --numstat "$base" "$M" -- "$f" | cut -f1,2 | tr '\t' '/')" \
    "$(lines "$base" "$f")" "$(lines "$M" "$f")"
done
echo
echo "== names the retained module is written against: uses in it; uses in main's engine.rs"
module=$(git show "$B:src/grobner/sigf4/symbolic.rs")
engine=$(git show "$M:src/grobner/sigf4/engine.rs")
for name in MonomialMap 'state.seen' 'cache.get' 'cache.insert' least_ratio lead_masks MonomialTable; do
  printf '%-14s %3s  %3s\n' "$name" "$(grep -c -- "$name" <<<"$module" || true)" "$(grep -c -- "$name" <<<"$engine" || true)"
done
if [ -n "$SCRATCH" ]; then
  echo
  echo "== trial merge of $B into $M (in $SCRATCH, aborted afterwards)"
  cd "$SCRATCH"
  git checkout -q --detach "$M"
  if git merge --no-commit --no-ff "$B" >/dev/null 2>&1; then
    echo "merges without a textual conflict"
  else
    for f in $(git diff --name-only --diff-filter=U); do
      echo "conflict: $f, $(grep -c '^<<<<<<<' "$f") hunks"
    done
  fi
  git merge --abort 2>/dev/null || git reset -q --hard "$M"
fi
