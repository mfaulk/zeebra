#!/bin/bash
# build.sh <tree> <target> <tag>
set -e
cd "$1"
export CARGO_TARGET_DIR="$2" RUSTC_WRAPPER="" CARGO_BUILD_JOBS=8 CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
cargo build -q --release --example zz_loop_2614 --example zz_school_2614
cp "$2/release/examples/zz_loop_2614" /private/tmp/claude-501/s/006766905503/scratchpad/bin/loop_$3
cp "$2/release/examples/zz_school_2614" /private/tmp/claude-501/s/006766905503/scratchpad/bin/school_$3
echo built $3
