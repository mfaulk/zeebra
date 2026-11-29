#!/usr/bin/env bash
# Build-time arm of #1171. Times each candidate profile's builds in a private target directory.
#
#   build-times.sh <source-dir> <out.jsonl> <first-rep> <last-rep> [id...]
#
# <source-dir> is an extracted archive of the measured commit, NOT a git checkout: the hot-leaf
# steps edit two files in it. Profile order rotates one place per repetition. Every record carries
# the 1-minute load and the cpuset width read immediately before the step.
#
# Steps, in order, per profile and repetition (target directory removed first):
#   cold-lib       cargo build --release --lib --timings          (dependencies included)
#   edit-fields    one-line edit in src/fields/prime_field_64.rs, cargo build --release --lib
#   edit-f4        one-line edit in src/grobner/f4/reduction.rs, cargo build --release --lib
#   examples       cargo build --release --examples --timings -j$RP_WIDE_JOBS    (lib already built)
#   edit-example   one-line edit in src/fields, cargo build --release --example f4_profile
#   bench-no-run   cargo bench --no-run -j$RP_WIDE_JOBS
#   edit-hot       (opt-in through RP_STEPS) change a constant read inside the 64-bit field
#                  multiply, so every instantiation of it changes; cargo build --release --lib.
#                  The probe edits above touch a function nothing calls, which is the best case
#                  for an incremental build; this one is the realistic hot-leaf edit.
#   edit-hot-example  (opt-in) the same edit, then cargo build --release --example f4_profile.
#                  Examples see the library with the dev-dependencies' features, which is a
#                  different unit from `--lib`'s, so the first example build of a repetition
#                  compiles that library from nothing. Put `edit-example` before this step to
#                  take that cost out, which is what makes it the warm research loop.
#
# RP_STEPS narrows the list (the cold build always runs). RP_INCREMENTAL=1 times
# `incremental = true`; RP_SUFFIX names its target directory and its `variant` in the records.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=research/1171-release-profile/profiles.sh
source "$HERE/profiles.sh"
SRC="$1"
OUT="$2"
FIRST="$3"
LAST="$4"
shift 4
IDS=("${@:-${RP_IDS[@]}}")
STEPS="${RP_STEPS:-edit-fields edit-f4 examples edit-example bench-no-run}"
WIDE="${RP_WIDE_JOBS:-48}"
SUFFIX="${RP_SUFFIX:-bt}"
FIELDS="$SRC/src/fields/prime_field_64.rs"
F4="$SRC/src/grobner/f4/reduction.rs"
[ ! -e "$SRC/.git" ] || { echo "refusing to edit a git checkout: $SRC" >&2; exit 64; }

probe() { # file value: set the probe function's body, appending the function on first use
  if grep -q 'fn rp1171_probe' "$1"; then
    sed -i "s/^pub fn rp1171_probe() -> u64 { [0-9]* }$/pub fn rp1171_probe() -> u64 { $2 }/" "$1"
  else
    printf '\n#[doc(hidden)]\n#[inline(never)]\npub fn rp1171_probe() -> u64 { %s }\n' "$2" >> "$1"
  fi
}

hot() { # value: the constant the 64-bit multiply reads, wired in on first use
  if ! grep -q 'RP1171_HOT' "$FIELDS"; then
    sed -i 's|^    fn mul(self, rhs: &PrimeFieldElement64<P>) -> Self::Output {$|&\n        let _ = core::hint::black_box(RP1171_HOT);|' "$FIELDS"
    printf '\nconst RP1171_HOT: u64 = 0;\n' >> "$FIELDS"
    grep -q 'black_box(RP1171_HOT)' "$FIELDS" || { echo "edit-hot: multiply not found" >&2; exit 65; }
  fi
  sed -i "s/^const RP1171_HOT: u64 = [0-9]*;$/const RP1171_HOT: u64 = $1;/" "$FIELDS"
}

counter=0
bump() { counter=$((counter + 1)); probe "$1" "$(( $(date +%s) * 100 + counter % 100 ))"; }

step() { # id rep name cargo-args...
  local id="$1" rep="$2" name="$3" load width t rc=0
  shift 3
  load="$(cut -d' ' -f1 /proc/loadavg)"
  width="$(nproc)"
  t="$(mktemp -p "$TMPDIR" rp-time.XXXXXX)"
  /usr/bin/time -o "$t" -f '%e %M %U %S' cargo "$@" "${RP_MOLD[@]}" \
    >> "$RP_ROOT/logs/$SUFFIX-$id-$rep.log" 2>&1 || rc=$?
  read -r wall rss user sys < <(tail -1 "$t")
  rm -f "$t"
  local unit=null
  if [ "$name" = cold-lib ] && [ "$rc" = 0 ]; then
    unit="$(python3 "$HERE/timings.py" "$CARGO_TARGET_DIR/cargo-timings/cargo-timing.html" || echo null)"
  fi
  local slowest=null
  if [ "$name" = examples ] && [ "$rc" = 0 ]; then
    slowest="$(python3 "$HERE/timings.py" --slowest 5 "$CARGO_TARGET_DIR/cargo-timings/cargo-timing.html" || echo null)"
  fi
  printf '{"profile":"%s","variant":"%s","rep":%s,"step":"%s","rc":%s,"wall_s":%s,"max_rss_kb":%s,"user_s":%s,"sys_s":%s,"load1":%s,"cpus":%s,"lto":"%s","codegen_units":%s,"incremental":%s,"zeebra_unit":%s,"slowest":%s,"jobs":%s,"at":"%s"}\n' \
    "$id" "$SUFFIX" "$rep" "$name" "$rc" "$wall" "$rss" "$user" "$sys" "$load" "$width" \
    "$CARGO_PROFILE_RELEASE_LTO" "$CARGO_PROFILE_RELEASE_CODEGEN_UNITS" "$CARGO_INCREMENTAL" \
    "$unit" "$slowest" "$WIDE" "$(date -Is)" >> "$OUT"
  echo "$id rep=$rep $name wall=$wall rss_kb=$rss load=$load rc=$rc"
}

cd "$SRC"
probe "$FIELDS" 0
probe "$F4" 0
case " $STEPS " in *" edit-hot"*) hot 0 ;; esac
n=${#IDS[@]}
for rep in $(seq "$FIRST" "$LAST"); do
  for k in $(seq 0 $((n - 1))); do
    id="${IDS[$(((k + rep) % n))]}"
    rp_env "$id" "$SUFFIX"
    rm -rf "$CARGO_TARGET_DIR"
    step "$id" "$rep" cold-lib build --release --locked --lib --timings
    for s in $STEPS; do
      case "$s" in
        edit-fields) bump "$FIELDS"; step "$id" "$rep" "$s" build --release --locked --lib ;;
        edit-f4) bump "$F4"; step "$id" "$rep" "$s" build --release --locked --lib ;;
        examples) step "$id" "$rep" "$s" build --release --locked --examples --timings -j"$WIDE" ;;
        edit-example) bump "$FIELDS"; step "$id" "$rep" "$s" build --release --locked --example f4_profile ;;
        edit-hot) counter=$((counter + 1)); hot "$(( $(date +%s) * 100 + counter % 100 ))"
          step "$id" "$rep" "$s" build --release --locked --lib ;;
        edit-hot-example) counter=$((counter + 1)); hot "$(( $(date +%s) * 100 + counter % 100 ))"
          step "$id" "$rep" "$s" build --release --locked --example f4_profile ;;
        bench-no-run) step "$id" "$rep" "$s" bench --locked --no-run -j"$WIDE" ;;
        *) echo "unknown step $s" >&2; exit 64 ;;
      esac
    done
    [ -n "${RP_KEEP:-}" ] || rm -rf "$CARGO_TARGET_DIR"
  done
done
