#!/usr/bin/env bash
# Compile kernels.rs to assembly for each target and print, per function, its instruction mix.
#
#   codegen.sh <out-dir> [target-cpu|--target TRIPLE]...
#
# Compilation and inspection only: a listing for a CPU this machine lacks shows what the compiler
# would emit there, and says nothing about how fast it runs.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
out="$1"; shift
mkdir -p "$out"
functions="dense_min dense_signed dense_m31_fold dense_wide mono_checked mono_deferred divides_early divides_flat"
for cpu in "$@"; do
  if [[ "$cpu" == aarch64* ]]; then
    flags=(--target "$cpu")
  else
    flags=(-C "target-cpu=$cpu")
  fi
  rustc -O "${flags[@]}" --emit asm -o "$out/kernels.$cpu.s" "$here/kernels.rs"
  for f in $functions; do
    awk -v f="$f:" '$1==f{on=1} on&&/cfi_endproc/{on=0} on' "$out/kernels.$cpu.s" \
      | grep -E '^[[:space:]]+[a-z]' | awk '{print $1}' | grep -v '^\.' | sort | uniq -c | sort -rn \
      | awk -v f="$f" -v c="$cpu" 'BEGIN{printf "%-10s %-15s", c, f} {printf " %s:%s", $2, $1} END{print ""}'
  done
done
