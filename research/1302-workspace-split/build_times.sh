#!/bin/bash
# build_times.sh <checkout>: wall seconds of rebuilds after a one-line touch, three readings each.
S=$(mktemp -d) # set TMPDIR to choose the drive
trap 'rm -rf "$S"' EXIT
cd "$1" || exit 1
export CARGO_TARGET_DIR=$S/target-1302 RUSTC_WRAPPER=
t() { # label, then the command
  local label=$1; shift
  local a b
  a=$(perl -MTime::HiRes=time -e 'print time')
  "$@" > /dev/null 2>&1 || echo "FAILED: $*"
  b=$(perl -MTime::HiRes=time -e 'print time')
  echo "$label $(perl -e "printf '%.1f', $b - $a")"
}
uptime
t "cold check --lib" cargo check --lib
t "cold test --lib --no-run" cargo test --lib --no-run
t "cold release --lib" cargo build --release --lib
for f in src/fields/prime_field_64.rs src/grobner/f4/mod.rs src/grobner/external/mod.rs; do
  for i in 1 2 3; do
    cp "$f" "$S/keep.rs"
    echo "// touch $i" >> "$f"
    t "$f check" cargo check --lib
    t "$f test-no-run" cargo test --lib --no-run
    t "$f release-lib" cargo build --release --lib
    cp "$S/keep.rs" "$f"
    cargo check --lib > /dev/null 2>&1
    cargo test --lib --no-run > /dev/null 2>&1
    cargo build --release --lib > /dev/null 2>&1
  done
done
uptime
