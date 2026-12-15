#!/usr/bin/env bash
# Each adapter that refuses a driver whose build stamp lacks `CARGO_PROFILE_RELEASE_LTO=fat;` and
# `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1;` must be paired with a provisioning script that sets both
# in the build environment: the driver's build.rs stamps the variables, not the resolved profile,
# so a `--profile release-fat` build without them is the same code and is still refused (#2135).
set -euo pipefail
repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
failures=0
checked=0
for pair in groebner_rs:groebner-rs sylvester:sylvester grobx:grobx; do
  adapter="$repo_root/src/grobner/external/${pair%%:*}.rs"
  script="$repo_root/tools/external/provision-${pair##*:}.sh"
  grep -q 'CARGO_PROFILE_RELEASE_LTO=fat;' "$adapter" || continue
  checked=$((checked + 1))
  for setting in CARGO_PROFILE_RELEASE_LTO=fat CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1; do
    if ! grep -qE "(^|[[:space:]])$setting([[:space:]]|\\\\|$)" "$script"; then
      echo "FAIL: ${script#"$repo_root"/} does not set $setting, which ${adapter#"$repo_root"/} requires in the stamp" >&2
      failures=$((failures + 1))
    fi
  done
done
if [[ $checked -eq 0 ]]; then
  echo "FAIL: no adapter requires a fat-LTO stamp; the pairing this test checks has moved" >&2
  exit 1
fi
[[ $failures -eq 0 ]] || exit 1
echo "ok: $checked provisioning scripts stamp the profile their adapters require"
