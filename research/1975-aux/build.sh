#!/bin/bash
set -eu
work=$1
target=$CARGO_TARGET_DIR/release
cp "$(dirname "$0")/driver.rs" "$work/driver.rs"
for n in 201 19 20 298 314; do
    p=2013265921
    if (( n <= 20 )); then p=2130706433; fi
    echo "const N: usize = $n; const P: u32 = $p;" >"$work/params.rs"
    rustc --edition=2021 -O -C codegen-units=8 "$work/driver.rs" \
        --extern zeebra="$target/libzeebra.rlib" \
        --extern rand="$RAND_RLIB" \
        -L "dependency=$target/deps" -o "$work/solve$n"
done
