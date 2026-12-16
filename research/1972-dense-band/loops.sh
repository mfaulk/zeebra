#!/usr/bin/env bash
# Print isolated AArch64 dense-loop assembly from the measured checkout.
set -euo pipefail
{
    echo 'const BAND_ROWS: usize = 4;'
    sed -n '28,29p;469,504p;525,537p' src/linalg/lane/band.rs
    echo 'struct Wide; impl Wide {'
    sed -n '799,807p' src/linalg/lane.rs
    cat <<'RS'
}
#[no_mangle]
unsafe fn band(cells: &mut [BandCell], values: &[u32], negated: [u32; 4], bound: u64) {
    dense_neon(cells, values, negated, bound)
}
#[no_mangle]
fn single(cells: &mut [u64], values: &[u32], negated: u32, bound: u64) {
    for (cell, &value) in cells.iter_mut().zip(values) {
        Wide::step::<true>(cell, value, negated, bound);
    }
}
#[no_mangle]
fn uncorrected(cells: &mut [u64], values: &[u32], negated: u32, bound: u64) {
    for (cell, &value) in cells.iter_mut().zip(values) {
        Wide::step::<false>(cell, value, negated, bound);
    }
}
RS
} | rustc - --crate-type lib --edition 2021 -O --emit asm -o -
