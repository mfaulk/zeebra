#!/usr/bin/env bash
# Flat user-mode cycle profile of one panel row: `profile.sh <id> <workers> <cpus> [engine]`.
# Writes <out>/<id>.w<workers>.{json,perf.data,top.txt}. Needs T (target dir) and W (work dir, holding
# catalog.json from `research/1333-m36-panel/catalog.py build`).
set -euo pipefail
id="$1"; workers="$2"; cpus="$3"; engine="${4:-adaptive}"
out="$W/profile"; mkdir -p "$out"; tag="$out/${id//@/_}.$engine.w$workers"
DEBUGINFOD_URLS='' taskset -c "$cpus" perf record -q -e cycles:u -F 1999 -o "$tag.perf.data" -- \
  "$T/release/examples/m34_matrix" --catalog "$W/catalog.json" --id "$id" --engine "$engine" \
  --workers "$workers" --wall-s 600 > "$tag.json" 2> "$tag.err"
DEBUGINFOD_URLS='' perf report -i "$tag.perf.data" --no-children --sort symbol --stdio 2>/dev/null \
  | grep -v '^#' | grep -v "^$" | cut -c1-200 | sed -n "1,40p" > "$tag.top.txt"
