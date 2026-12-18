#!/usr/bin/env bash
# #2250: build the one `m34_matrix` that serves both band-width arms, from a git archive of COMMIT, in
# an empty target directory, and write build.json (commit, binary path, SHA-256) beside this script.
set -euo pipefail
commit="${1:?usage: build.sh COMMIT}"
work=/buildcache/cargo-target/zeebra-2250/pub
here="$(cd "$(dirname "$0")" && pwd)"
rm -rf "$work"
mkdir -p "$work/src"
git -C "$here/../.." archive --format=tar --output="$work/src.tar" "$commit"
tar -xf "$work/src.tar" -C "$work/src"
cd "$work/src"
CARGO_TARGET_DIR="$work/target" RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 \
  cargo build --release --locked -j24 --example m34_matrix
bin="$work/target/release/examples/m34_matrix"
printf '{"commit": "%s", "binary": "%s", "sha256": "%s"}\n' \
  "$(git -C "$here" rev-parse "$commit")" "$bin" "$(sha256sum "$bin" | cut -d' ' -f1)" > "$here/build.json"
