#!/usr/bin/env bash
# Candidate release profiles of #1171, as environment overrides of [profile.release].
# Source this, then call `rp_env <id> [suffix]`: it exports the overrides and a private target
# directory under $RP_ROOT.
# shellcheck shell=bash

RP_ROOT="${RP_ROOT:-/buildcache/cargo-target/zeebra-1171}"
export RP_IDS=(P0 P1 P2 P3a P3b P4)
# The workstation's ~/projects/.cargo/config.toml links with mold. An archive tree under
# /buildcache is outside that directory, so the flag is restated here to time the build the
# owner actually runs.
export RP_MOLD=(--config 'target.x86_64-unknown-linux-gnu.rustflags=["-C","link-arg=-fuse-ld=mold"]')

rp_settings() { # id -> "lto codegen-units"
  case "$1" in
    P0) echo "fat 1" ;;
    P1) echo "thin 16" ;;
    P2) echo "false 16" ;;
    P3a) echo "false 64" ;;
    P3b) echo "false 256" ;;
    P4) echo "thin 1" ;;
    # Not in the issue's list: no LTO of any kind, added once P2/P3 showed that the library's
    # build time past 16 units is bounded by something other than the unit count (document §3).
    P5) echo "off 16" ;;
    *) echo "unknown profile id: $1" >&2; return 64 ;;
  esac
}

rp_env() { # id [target-suffix]
  local s
  s="$(rp_settings "$1")" || return
  export CARGO_PROFILE_RELEASE_LTO="${s% *}" CARGO_PROFILE_RELEASE_CODEGEN_UNITS="${s#* }"
  export RUSTC_WRAPPER="" CARGO_INCREMENTAL="${RP_INCREMENTAL:-0}"
  export TMPDIR="$RP_ROOT/tmp" CARGO_TARGET_DIR="$RP_ROOT/$1${2:+-$2}"
  unset RUSTFLAGS
  mkdir -p "$TMPDIR"
}
