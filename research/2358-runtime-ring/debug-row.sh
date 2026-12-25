#!/bin/bash
# One debug row of docs/research/2358-runtime-ring-rfc.md §3: CI's dev settings, four jobs, and the
# one rustc whose argument list contains MATCH run under /usr/bin/time -l with -Zdump-mono-stats.
#
#   SCRATCH=<a directory outside the worktree> debug-row.sh LABEL MATCH CRATE cargo ARGS...
#
#   debug-row.sh H0 "--crate-name zeebra --edition=2021 src/lib.rs" zeebra cargo test --lib --no-run
#   debug-row.sh H1 "--crate-name zeebra --edition=2021 src/lib.rs" zeebra \
#       cargo test --lib --no-run --features proto-ring-harness-test
#   debug-row.sh D0 "--crate-name zeebra --edition=2021 src/lib.rs" zeebra cargo build --lib
#   debug-row.sh T1 "--crate-name proto_ring_dispatch" proto_ring_dispatch \
#       cargo test --test proto_ring_dispatch --no-run
#   debug-row.sh D2 "--crate-name zeebra --edition=2021 src/lib.rs" zeebra \
#       cargo test --features proto-ring-facade --test proto_ring_facade --test proto_runtime_extension
#
# Prints one JSON line and appends it to $SCRATCH/log.txt. macOS's /usr/bin/time format.
set -u
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
label="$1"; match="$2"; crate="$3"; shift 3
mono="$SCRATCH/mono-$label"; rm -rf "$mono"; mkdir -p "$mono"
export CARGO_TARGET_DIR="$SCRATCH/target" CARGO_BUILD_JOBS=4 RUSTFLAGS='' RUSTC_BOOTSTRAP=1
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_DEV_CODEGEN_UNITS=64 CARGO_INCREMENTAL=0
export RUSTC_WRAPPER="$here/wrap.sh" WRAP_MATCH="$match" WRAP_TIME="$SCRATCH/$label.time"
export WRAP_EXTRA="-Zdump-mono-stats=$mono -Zdump-mono-stats-format=json"
rm -f "$WRAP_TIME"
start=$(date +%s)
"$@" > "$SCRATCH/$label.out" 2>&1; rc=$?
end=$(date +%s)
python3 - "$label" "$rc" "$WRAP_TIME" "$mono/$crate.mono_items.json" $((end - start)) <<'PY' | tee -a "$SCRATCH/log.txt"
import sys, re, json, pathlib
label, rc, t, m, wall = sys.argv[1:]
out = {'label': label, 'rc': int(rc), 'cargo_wall_s': int(wall)}
p = pathlib.Path(t)
if p.exists():
    s = p.read_text()
    out['rustc_real_s'] = float(re.search(r'([\d.]+) real', s)[1])
    out['rustc_user_s'] = float(re.search(r'([\d.]+) user', s)[1])
    out['peak_rss_gib'] = round(int(re.search(r'(\d+)\s+maximum resident', s)[1]) / 2**30, 2)
p = pathlib.Path(m)
if p.exists():
    items = json.loads(p.read_text())
    out['instantiations'] = sum(i['instantiation_count'] for i in items)
    out['generic_functions'] = len(items)
print(json.dumps(out))
PY
exit $rc
