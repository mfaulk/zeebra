BIN=/buildcache/cargo-target/zeebra-2280/release/examples/band_replay
mkdir -p /buildcache/cargo-target/zeebra-2280/k-ae220/replay-2
for f in /buildcache/cargo-target/zeebra-2280/k-ae220/run-8x8/trace/band-182828-w4-A.zbbt /buildcache/cargo-target/zeebra-2280/k-ae220/run-8x8/trace/band-182828-w4-C.zbbt /buildcache/cargo-target/zeebra-2280/k-ae220/run-8x8/trace/band-214899-w4-A.zbbt /buildcache/cargo-target/zeebra-2280/k-ae220/run-8x8/trace/band-214899-w4-C.zbbt /buildcache/cargo-target/zeebra-2280/k-ae220/run-9x9/trace/band-318393-w4-A.zbbt /buildcache/cargo-target/zeebra-2280/k-ae220/run-9x9/trace/band-318393-w4-C.zbbt /buildcache/cargo-target/zeebra-2280/k-ae220/run-9x9/trace/band-384973-w4-A.zbbt /buildcache/cargo-target/zeebra-2280/k-ae220/run-9x9/trace/band-384973-w4-C.zbbt; do
  n=$(basename "$f" .zbbt)-$(basename "$(dirname "$(dirname "$f")")")
  "$BIN" run "$f" 32 1 3 0,16384,d4096,d16384,d65536 > "/buildcache/cargo-target/zeebra-2280/k-ae220/replay-2/$n.run.t32.txt" 2>&1
done
"$BIN" run /buildcache/cargo-target/zeebra-2280/k-ae220/run-9x9/trace/band-384973-w4-C.zbbt 8 1 3 0,d4096,d16384,d65536 > "/buildcache/cargo-target/zeebra-2280/k-ae220/replay-2/band-384973-w4-C-run-9x9.run.t8.txt" 2>&1
python3 -I - <<'P'
import collections, re, statistics
S = '/buildcache/cargo-target/zeebra-2280/k-ae220'
w = collections.defaultdict(list)
for line in open(S + '/replay-2/band-384973-w4-C-run-9x9.run.t32.txt'):
    kv = dict(p.split('=', 1) for p in line.split() if '=' in p)
    if kv.get('arm', '').startswith('dense'):
        w[kv['arm']].append(int(kv['wall_ns']))
best = min(w, key=lambda a: statistics.median(w[a]))
open(S + '/choice.env', 'w').write('BLOCK=d' + best[5:] + '\n')
print('chosen', best, {a: statistics.median(v) for a, v in w.items()})
P
