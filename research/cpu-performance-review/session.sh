#!/usr/bin/env bash
# The review's measurement session: `session.sh <out-dir>`, with BIN and CATALOG as for ab.sh.
#
# Development mode: no CCD reservation and no exclusive lock, so read the paired ratios and not the
# absolute walls. `aa` is the baseline arm again under an unused variable, the A/A control.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
out="$1"; mkdir -p "$out"
wide="base:ZB_EXP=0,aa:ZB_NOOP=1,wide:ZB_EXP=2,scan:ZB_EXP=4"
lane="base:ZB_LANE=0,aa:ZB_NOOP=1,signed:ZB_LANE=1"
# 64-bit fields, one worker. eco-13 and noon-9 were not looked at while writing the variants.
"$here/ab.sh" "$out/wide-w1.jsonl" 1 8 5 "$wide" \
  katsura-12@goldilocks gen-chandrasekhar-h-12@goldilocks eco-13@goldilocks noon-9@goldilocks \
  mq-full-12-s0@goldilocks eco-12@w59 katsura-12@w59
# The same at 16 workers on CCDs 1-2.
"$here/ab.sh" "$out/wide-w16.jsonl" 16 8-23 5 "$wide" \
  katsura-12@goldilocks gen-chandrasekhar-h-12@goldilocks eco-13@goldilocks \
  mq-full-12-s0@goldilocks katsura-13@goldilocks eco-12@w59
# The 31-bit lane's signed step.
"$here/ab.sh" "$out/lane-w1.jsonl" 1 8 7 "$lane" \
  katsura-12@m31 mq-full-12-s0@m31 eco-12@m31 noon-9@m31 gen-chandrasekhar-h-12@m31
"$here/ab.sh" "$out/lane-w16.jsonl" 16 8-23 7 "$lane" mq-full-12-s0@m31 katsura-12@m31
