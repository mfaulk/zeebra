#!/bin/bash
set -eu
work=$1
target=$CARGO_TARGET_DIR/debug
cp "$(dirname "$0")/rows.rs" "$work/rows.rs"
for n in 7 3 8 10 4 13 23 9; do
    echo "$n" > "$work/arity.rs"
    rustc --edition=2021 "$work/rows.rs" --extern zeebra="$target/libzeebra.rlib" \
        -L "dependency=$target/deps" -o "$work/rows$n"
done
