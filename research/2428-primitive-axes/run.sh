#!/usr/bin/env bash
# The #2428 laptop sweep: input structure, worker scaling, mixed-radix lengths and allocation, on
# the #1206 harness. Writes <set>.md (the harness's table) and <set>.jsonl (every number each arm
# printed) into the directory given, one set after another.
#
#   research/2428-primitive-axes/run.sh <zeebra-example-binary> <out-dir> [<set>...]
#
# Sets: workers, ntt, cliff, planted, structure. Default: all of them, in that order.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
harness="$here/../../tools/external/univariate-primitives-compare.sh"
bin="$1"
out="$2"
shift 2
sets="${*:-workers ntt cliff planted structure}"
work="${TMPDIR:-/tmp}/univariate-2428-jobs"
mkdir -p "$out"

sweep() { # <set> <env...>
  local set="$1"
  shift
  env "$@" RECORDS="$out/$set.jsonl" "$harness" "$bin" "$work" >> "$out/$set.md"
}

for set in $sets; do
  rm -f "$out/$set.md" "$out/$set.jsonl"
  case "$set" in
    structure)
      # NTL's vector interpolation is quadratic (#1206), so interpolation stops at 2^13.
      sweep structure FIELDS="koalabear goldilocks p64m59" \
        STRUCTURES="dense sparse16 sparse256" PRIMITIVES="mul divrem gcd resultant" \
        SIZES="1024 8192 65536" ROUNDS=2 CAP_S=2
      sweep structure FIELDS="koalabear goldilocks p64m59" \
        STRUCTURES="dense sparse16" PRIMITIVES=interpolate SIZES="1024 8192" ROUNDS=2 CAP_S=2 ;;
    planted)
      sweep planted FIELDS="koalabear m31 goldilocks p64m59" \
        STRUCTURES="gcdhalf gcdone gcdnear sqfree" PRIMITIVES="gcd resultant" \
        SIZES="1024 8192 32768" ROUNDS=2 CAP_S=2 ;;
    workers)
      for threads in 1 2 4 8; do
        sweep workers THREADS="$threads" FIELDS="koalabear goldilocks" \
          PRIMITIVES="mulfft divrem gcd" SIZES="16384 65536" ROUNDS=2 CAP_S=2
        # NTL's quadratic interpolation would take most of the budget here, so FLINT alone.
        sweep workers THREADS="$threads" FIELDS="koalabear goldilocks" NTL_DRIVER=none \
          PRIMITIVES=interpolate SIZES="16384 65536" ROUNDS=2 CAP_S=2
      done ;;
    ntt)
      for threads in 1 2 4 8; do
        sweep ntt THREADS="$threads" FIELDS="babybear koalabear goldilocks" PRIMITIVES=ntt \
          SIZES="4096 65536 1048576" ROUNDS=3 CAP_S=2
      done
      # Mixed-radix lengths 2^k, 3·2^k and 5·2^k: BabyBear (p - 1 = 2^27·3·5) and Goldilocks.
      sweep ntt FIELDS="babybear goldilocks" PRIMITIVES=ntt ROUNDS=3 CAP_S=2 \
        SIZES="16384 24576 32768 40960 49152 65536 81920 98304 131072" ;;
    cliff)
      # A product of two degree-n operands has 2n + 1 coefficients, so n = 2^k pads the transform
      # to 2^(k+2) where n = 2^k − 1 needs 2^(k+1).
      sweep cliff FIELDS="babybear m31 goldilocks p64m59" PRIMITIVES=mulfft ROUNDS=3 CAP_S=2 \
        SIZES="16383 16384 65535 65536 262143 262144" ;;
    *) echo "unknown set $set" >&2; exit 2 ;;
  esac
done
