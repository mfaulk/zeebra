#!/usr/bin/env bash
# The install half of the driver provisioners, with cargo replaced by a stub that writes the binary.
set -euo pipefail
repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
fail() { echo "FAIL: $*" >&2; exit 1; }

mkdir -p "$work/stub"
cat >"$work/stub/cargo" <<'STUB'
#!/usr/bin/env bash
mkdir -p "$CARGO_TARGET_DIR/$STUB_PROFILE"
printf '#!/usr/bin/env bash\necho stub-driver\n' >"$CARGO_TARGET_DIR/$STUB_PROFILE/$STUB_BINARY"
chmod +x "$CARGO_TARGET_DIR/$STUB_PROFILE/$STUB_BINARY"
{
  echo "incremental=${CARGO_INCREMENTAL:-unset}"
  echo "lto=${CARGO_PROFILE_RELEASE_LTO:-unset} units=${CARGO_PROFILE_RELEASE_CODEGEN_UNITS:-unset}"
} >"$CARGO_TARGET_DIR/env"
STUB
chmod +x "$work/stub/cargo"

# script, target override, installed binary, profile directory
check() {
  local script="$1" target_var="$2" binary="$3" profile="$4"
  local case_dir="$work/$binary"
  local installed="$case_dir/prefix/bin/$binary"
  mkdir -p "$case_dir/prefix/bin" "$case_dir/old"
  provision() {
    env PATH="$work/stub:$PATH" "$target_var=$case_dir/target" ZEEBRA_EXT_PREFIX="$case_dir/prefix" \
      STUB_BINARY="$binary" STUB_PROFILE="$profile" CARGO_INCREMENTAL=1 \
      bash "$repo_root/tools/external/$script"
  }

  # A previous install left a symlink into a build directory: it is replaced, not written through.
  echo old >"$case_dir/old/$binary"
  ln -s "$case_dir/old/$binary" "$installed"
  local out
  out="$(provision)"
  [[ "$out" == "stub-driver" ]] || fail "$script did not run the installed driver: $out"
  [[ -f "$installed" && ! -L "$installed" ]] || fail "$script: installed driver is not a regular file"
  [[ "$(cat "$case_dir/old/$binary")" == "old" ]] || fail "$script wrote through the old symlink"

  # The measured binary is never built incrementally, whatever the calling shell exports.
  grep -qx "incremental=0" "$case_dir/target/env" || fail "$script: CARGO_INCREMENTAL not 0"

  # The driver's build.rs stamps these two variables, not the resolved profile, and the adapter
  # refuses a stamp without them as an unrecognized release profile (#2135).
  grep -qx "lto=fat units=1" "$case_dir/target/env" || fail "$script: build stamp would not be fat LTO at one unit"

  # The installed driver survives removal of the build directory.
  rm -rf "$case_dir/target"
  [[ "$("$installed")" == "stub-driver" ]] || fail "$script: driver depends on the build directory"

  # A dangling symlink, the state a swept build directory leaves, is also replaced.
  rm -f "$installed"
  ln -s "$case_dir/gone/$binary" "$installed"
  provision >/dev/null
  [[ -f "$installed" && ! -L "$installed" ]] || fail "$script: dangling symlink was not replaced"
}

check provision-grobx.sh ZEEBRA_GROBX_TARGET grobx-driver release-fat
check provision-groebner-rs.sh ZEEBRA_GROEBNER_RS_TARGET groebner-rs-driver release-fat
check provision-sylvester.sh ZEEBRA_SYLVESTER_TARGET sylvester-driver release-fat

# The helper refuses a wrong argument count with the could-not-run status.
rc=0
bash "$repo_root/tools/external/install-driver.sh" only-one 2>/dev/null || rc=$?
[[ $rc -eq 2 ]] || fail "install-driver.sh usage error exited $rc, want 2"

echo "provision-drivers-test: ok"
