#!/usr/bin/env bash
# Build the GPL driver as a separate executable with pinned source and lockfile.
set -euo pipefail
repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
driver_target="${ZEEBRA_GROBX_TARGET:-/buildcache/cargo-target/zeebra-grobx}"
install_prefix="${ZEEBRA_EXT_PREFIX:-$HOME/.local/opt/zeebra-ext}"
mkdir -p "$driver_target/tmp" "$install_prefix/bin"
(
  cd "$repo_root/tools/external/grobx-driver"
  # CARGO_INCREMENTAL=0: an incremental release build of a measured binary reads slow (#1626).
  # The CARGO_PROFILE_RELEASE_* pair restates release-fat for build.rs, which stamps these variables
  # and not the resolved profile; the adapter refuses a stamp without them (#2135).
  CARGO_TARGET_DIR="$driver_target" TMPDIR="$driver_target/tmp" RUSTC_WRAPPER='' CARGO_INCREMENTAL=0 \
    CARGO_PROFILE_RELEASE_LTO=fat CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 \
    RUSTFLAGS='-C target-cpu=x86-64-v3' cargo build --profile release-fat --locked
)
"$repo_root/tools/external/install-driver.sh" \
  "$driver_target/release-fat/grobx-driver" "$install_prefix/bin/grobx-driver"
"$install_prefix/bin/grobx-driver" --version
