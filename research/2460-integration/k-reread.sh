#!/usr/bin/env bash
# The K re-read the plan asks for after a go (docs/MILESTONE-WORKING-CORES.md, section 3 C): #2280's
# blocked two-pass sweep on the second lane's scheduler, one pair on the bilinear 8x8 call at
# BabyBear, 32 workers. Development mode, as K's own pair was (research/2280-band-kernel/pair-8x8.sh):
# the sweep is chosen by ZEEBRA_BAND_BLOCK, which a bench-job arm cannot carry.
#   k-reread.sh OUT_DIR      with build-kband.json beside this script and CCDs 1-4 reserved
# One binary, two calls: shipped (the variable unset), then blocked (d65536, K's choice).
# Exit 0: both calls complete with one basis digest; 1: they differ or one did not complete; 2: a
# missing binary or record.
set -uo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
out=${1:?k-reread.sh OUT_DIR}
block=${BLOCK:-d65536}
record_sha=ee00d7f2cfbffbf70d7007301ba088dc48902c341a748db96f9ab5761412bc91
built="$here/build-kband.json"
[ -f "$built" ] || { echo "k-reread.sh: run build.sh <commit> kband first" >&2; exit 2; }
sha=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["sha256"])' "$built")
bin=$(python3 "$root/tools/pinned_store.py" get "$sha") || { echo "k-reread.sh: no pinned binary $sha" >&2; exit 2; }
rec=$(python3 "$root/tools/pinned_store.py" get "$record_sha") || { echo "k-reread.sh: no pinned record" >&2; exit 2; }
mkdir -p "$out/tmp"
export TMPDIR=$out/tmp
call() {
  local name=$1; shift
  date -u +%FT%TZ > "$out/$name.started"
  env "$@" taskset -c 8-39 "$bin" --catalog "$rec" --id bilinear-8x8-s1@babybear --workers 32 --task gb \
    --engine adaptive --wall-s 3600 --live-budget-mb 68720 --matrix-side 100000000 --conversion-mb 68720 \
    --conversion-dimension 40000 --memory-ceiling 68719476736 --stages > "$out/$name.json" 2> "$out/$name.stderr"
  echo "$name rc $?"
  date -u +%FT%TZ > "$out/$name.ended"
}
call shipped -u ZEEBRA_BAND_BLOCK
call blocked ZEEBRA_BAND_BLOCK="$block"
python3 -I - "$out" "$sha" "$block" <<'PY'
import json, sys
out, sha, block = sys.argv[1:]
r = {}
for name in ('shipped', 'blocked'):
    try:
        r[name] = json.loads(open(f'{out}/{name}.json').read().strip().splitlines()[-1])
    except (OSError, ValueError, IndexError):
        r[name] = {}
print(f'binary {sha[:12]}, block {block}')
for name, v in r.items():
    print(name, {k: v.get(k) for k in ('status', 'basis_sha256', 'call_ns', 'call_cpu_ns', 'band_rows', 'claim_head_pivots')})
a, b = r['shipped'], r['blocked']
if a.get('call_ns') and b.get('call_ns'):
    print(f"blocked / shipped: {b['call_ns'] / a['call_ns']:.3f}")
same = a.get('basis_sha256') and a.get('basis_sha256') == b.get('basis_sha256')
sys.exit(0 if same and a.get('status') == b.get('status') == 'complete' else 1)
PY
