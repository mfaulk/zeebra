#!/usr/bin/env bash
# Build one `m34_matrix` arm from a git archive of COMMIT in an empty target directory, and record
# its commit and SHA-256 in build-ARM.json beside this script. Run once for `main-off` (main, every
# switch at its old default) and once for `flipped` (the branch), with the same toolchain.
set -euo pipefail
arm="${1:?usage: build.sh ARM COMMIT}"
commit="${2:?usage: build.sh ARM COMMIT}"
work="/buildcache/cargo-target/zeebra-2244/$arm"
here="$(cd "$(dirname "$0")" && pwd)"
root="$(git -C "$here" rev-parse --show-toplevel)"
rm -rf "$work"
mkdir -p "$work/src"
git -C "$root" archive --format=tar --output="$work/src.tar" "$commit"
tar -xf "$work/src.tar" -C "$work/src"
cd "$work/src"
CARGO_TARGET_DIR="$work/target" RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 \
  cargo build --release --locked -j24 --example m34_matrix
bin="$work/target/release/examples/m34_matrix"
printf '{"arm": "%s", "commit": "%s", "binary": "%s", "sha256": "%s"}\n' "$arm" \
  "$(git -C "$here" rev-parse "$commit")" "$bin" "$(sha256sum "$bin" | cut -d' ' -f1)" > "$here/build-$arm.json"
