#!/bin/bash
# #1410 (M38): the probe study's lines, one solve a row at one worker, with the instrument's caches
# seeing the table's own entry size (pown) and then 32-byte entries.
#
#   probes.sh BIN CATALOG OUTDIR ROW...
#
# BIN is m34_matrix built with probes.patch and --features research-sigf4-probes. Writes
# OUTDIR/pown-ROW.line and OUTDIR/p32-ROW.line, the stderr line starting `sigf4-probes `.
set -eu
BIN=$1; CATALOG=$2; OUT=$3; shift 3
mkdir -p "$OUT"
for id in "$@"; do
  for entry in own 32; do
    if [ "$entry" = own ]; then setting=ZB_1410_NONE=1; else setting=ZB_1410_ENTRY=32; fi
    env "$setting" "$BIN" --catalog "$CATALOG" --id "$id" --engine sig --workers 1 \
      2>&1 >/dev/null | grep '^sigf4-probes ' | sed 's/^sigf4-probes //' > "$OUT/p$entry-$id.line"
  done
done
