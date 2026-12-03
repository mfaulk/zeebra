#!/usr/bin/env bash
# matrix.sh: the cold build and the rebuild after a one-line library edit, per profile and target.
#
#   ZB_ROOT, SRC   as build-time.sh; SRC is edited (edit.py), so it must be an extracted tree
#   TAG            row-label prefix, default `base`
#   STEPS          of `rel0 rel1 ci dev`: release at CARGO_INCREMENTAL 0 and 1, ci-release at 0,
#                  dev at 1 (each profile's own default, and the workstation's for `release`)
#   TARGETS        of `lib quick sig m34`
#   KEEP=1         keep each target directory (about 5 GiB for the harness)
#
# Every cell is built from an empty directory of its own, so a cold example build includes the
# library. Builds run one at a time.
HERE="$(cd "$(dirname "$0")" && pwd)"
B="${ZB_ROOT:?set ZB_ROOT to a scratch directory on /buildcache}"
export SRC="${SRC:?set SRC to the extracted tree}" GATE="${GATE:-6}"
tag="${TAG:-base}"
one() { # one <profile-name> <incr> <target-name> <cargo args...>
  local prof="$1" incr="$2" tgt="$3"; shift 3
  local dir="m-$tag-$prof-i$incr-$tgt"
  COLD=1 INCR=$incr "$HERE/build-time.sh" "$tag-$prof-$tgt-cold-i$incr" "$dir" "$@"
  python3 "$HERE/edit.py" "$SRC"
  INCR=$incr "$HERE/build-time.sh" "$tag-$prof-$tgt-edit-i$incr" "$dir" "$@"
  [ "${KEEP:-0}" = 1 ] || rm -rf "${B:?}/$dir"
}
targets() { # targets <profile-name> <incr> <profile args...>
  local prof="$1" incr="$2"; shift 2
  for t in ${TARGETS:-lib quick sig m34}; do
    case $t in
      lib) one "$prof" "$incr" lib "$@" --lib ;;
      quick) one "$prof" "$incr" quick "$@" --example quickstart ;;
      sig) one "$prof" "$incr" sig "$@" --features research-sigf4 --example sig_f4_study ;;
      m34) one "$prof" "$incr" m34 "$@" --example m34_matrix ;;
    esac
  done
}
for step in ${STEPS:-rel0 rel1 ci dev}; do
  case $step in
    rel0) targets release 0 --release ;;
    rel1) targets release 1 --release ;;
    ci) targets ci-release 0 --profile ci-release ;;
    dev) targets dev 1 ;;
  esac
done
