#!/usr/bin/env bash
# Builds `m34_matrix --release` at one commit, from a `git archive` of it, into its own target
# directory. Run from the repository.
# usage: build.sh COMMIT [JOBS] [NAME] [extra cargo args...]
#   NAME (default COMMIT) names the source and target directories, so one commit can be built
#   twice with a patch applied to the second tree: PATCH=<file.py> is run in the tree first, and
#   PATCH=<file.diff> is applied to it.
set -euo pipefail
commit=$1
jobs=${2:-12}
name=${3:-$commit}
shift $(( $# < 3 ? $# : 3 ))
root=${ROOT:-/buildcache/cargo-target/zeebra-1488}
src=$root/src/$name
if [ ! -d "$src" ]; then
  mkdir -p "$src"
  git archive --format=tar "$commit" | tar -x -C "$src"
  case "${PATCH:-}" in
    "") ;;
    *.diff) patch -s -p1 -d "$src" < "$PATCH" ;;
    *) (cd "$src" && python3 "$PATCH") ;;
  esac
fi
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
export CARGO_TARGET_DIR=$root/t/$name
mkdir -p "$CARGO_TARGET_DIR/tmp"
export TMPDIR=$CARGO_TARGET_DIR/tmp
cd "$src"
start=$(date +%s)
cargo build --release -j"$jobs" --example m34_matrix "$@" 2>&1 | tail -3
echo "built $name ($commit) in $(( $(date +%s) - start )) s"
