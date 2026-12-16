# Fetching records for the nightly replays (#1301)

**Verdict:** pending. Keep the 4 MiB fixture limit and fetch the M28 reference by path.

**Measured at:** `8e0a37eccd71cc45e960e8063374b8a01043b04a`, 2026-12-16 UTC.
Apple M4 Pro, macOS 15.7.3, Python 3.14.2, Git 2.50.1. These are stored blob
bytes summed by path. Git compression, caching and transfer times are outside
this measurement.

## One reference file crosses the job boundary

Applying the [migration plan](records-repository.md#each-reader-afterwards) gives
459,209,480 bytes across 85 paths for the default nightly replay at this pin.
Fetching all proposed exports in the eight directories used by this job would instead
require 646,624,701 bytes across 1,857 paths.

The largest difference comes from `research/comparand-scaling/`. The only
default Python reader observed there was
`research/m28-current-baseline/summarize.py --check`. It opened `singular-reference31-v1.json.gz` twelve times. Count its
7,801,713 bytes once. The whole directory would bring 164,265,990 bytes of
exported records. Fetching just that reference alongside the other seven whole
directories drops the total to **490,160,424 bytes**, saving 156,464,277 bytes
per cold checkout. The separate comparand replay still needs its own records.

| Directory under research | Opened paths to fetch | Bytes for those paths | Bytes for directory |
|---|---:|---:|---:|
| comparand-scaling | 1 | 7,801,713 | 164,265,990 |
| competitive | 9 | 53,756,315 | 83,775,668 |
| concurrent-pivots | 14 | 5,678,560 | 5,757,094 |
| elimination-kernels | 9 | 10,586,659 | 10,586,659 |
| grobx-randomization | 1 | 10,244,676 | 11,087,542 |
| m28-current-baseline | 14 | 357,890,364 | 357,897,913 |
| selective-backward | 33 | 5,534,971 | 5,534,971 |
| worker-pool | 4 | 7,716,222 | 7,718,864 |

### Independent checkout test

In a disposable clone at the measured commit, excluding all 1,725 gzip
archives from that directory made the first check fail with `FileNotFoundError`
for the reference. With that one archive present the second check validated
the frozen plans, basis references, points and stage models. All other
directories and the non-gzip files were present throughout.

```bash
git sparse-checkout set --no-cone '/*' '!/research/comparand-scaling/**/*.gz'
python3 research/m28-current-baseline/summarize.py --check  # expected missing reference
git sparse-checkout set --no-cone '/*' '!/research/comparand-scaling/**/*.gz' \
  '/research/comparand-scaling/singular-reference31-v1.json.gz'
python3 research/m28-current-baseline/summarize.py --check
```

## Fixture limit

The offline preview with these traces selected 8,430 records in 277 manifests
(8,319 distinct blobs, 1,357,014 manifest bytes). The 4 MiB rule kept 225 raw
fixtures. The union of traced raw reads covered 2,034 paths in 60 directories.

| Limit per directory | Raw fixtures | Fixture bytes | PR paths to fetch | Default nightly paths to fetch |
|---|---:|---:|---:|---:|
| 1 MiB | 137 | 17,978,577 | 71 | 103 |
| 2 MiB | 191 | 22,479,912 | 17 | 103 |
| 2.5 MiB | 225 | 27,600,521 | 1 | 85 |
| 4 MiB | 225 | 27,600,521 | 1 | 85 |
| 8 MiB | 276 | 46,530,274 | 1 | 34 |

At 4 MiB the one observed PR exception was the 39,553,974-byte `giac` input.
Raising the threshold to 8 MiB adds 18,929,753 bytes to every full checkout
while leaving that exception in place. Lowering it to 2 MiB saves 5,120,609
bytes but sends 16 more PR paths to the records repository. The 2.5 MiB
and 4 MiB policies selected identical files here.

The separate comparand replay validated 1,416 retained attempts and reproduced
the board. It opened 1,725 proposed exports totalling 159,696,335 bytes. The
other traced nightly sets outside default and comparand needed no exports
at 4 MiB.
## Reproduction and limits

Use a clean full checkout of the measured commit for tracing. The following
Bash commands assume a fresh temporary directory. Review the extracted
commands before running them. They are specific to the pinned CI scripts.

```bash
export PYTHONDONTWRITEBYTECODE=1
out=$(mktemp -d)
trace() {
    python3 tools/records-inventory.py trace "$out/$1.log" -- "${@:2}" \
        >"$out/$1.out" 2>&1 || echo "partial $1"
}
bash scripts/agent-checks.sh --list >"$out/agent"
i=0
while read -r -a cmd; do
    i=$((i+1))
    if [[ ${cmd[0]} == regenerates ]]; then cmd=("${cmd[@]:2}"); fi
    if [[ ${cmd[0]} == python3 ]]; then trace "pr-$i" "${cmd[@]}"; fi
done <"$out/agent"
awk '/^ +python3 / && NR != 180 {
    sub(/ +[|>] .*/, "")
    sub(/^ +/, "")
    print "trace nightly-" NR " " $0
}' tools/ci-research.sh >"$out/steps"
cat "$out/steps"
# After reviewing the generated commands
source "$out/steps"
cat "$out"/*.log >"$out/combined"
python3 tools/records-inventory.py preview . "$(git rev-parse HEAD)" --trace "$out/combined"
python3 tools/records-inventory.py files --trace "$out/combined" >"$out/files"
```

Use the first field of each trace to select `read` rows. Intersect their
unique paths with the `move` rows in `files`. For whole directories, take
all `move` rows sharing the same first component below `research/`. Keep
the jobs separate when summing. In the pinned script, lines 32–120 supply
the default set, line 130 runs the comparand replay and lines 163–171 cover
the other traced sets.

Of 144 commands, 142 completed successfully. These traces cover the 61 Python
commands listed by the agent check runner
(including table generators) and the Python steps of the research sets
except the seed-agreement run requiring a release binary. They omit shell
and native reads, including the shell sides of table comparisons.
The bench-park tests failed on macOS timestamp formatting and the comparand
scaling tests lacked `os.sched_getaffinity`. Neither produced a trace entry.
Repeat on Linux before freezing the fixture list.

To reproduce the threshold comparison in the same shell, vary the inventory
module's in-memory constant. The threshold applies to the sum of distinct raw
paths opened in a directory across all jobs. Static fixtures always stay.

```bash
python3 - "$out" <<'PY'
import runpy, sys
from pathlib import Path

logs = Path(sys.argv[1])
inventory = runpy.run_path("tools/records-inventory.py")
_, files, opened, _, named = inventory["inventory"](".", [logs / "combined"])
size = {path: n for path, _, n in files}
def reads(paths):
    return {p for p, kinds in inventory["read_traces"](paths).items() if "read" in kinds}

pr = reads(logs.glob("pr-*.log"))
nightly = reads(p for p in logs.glob("nightly-*.log") if int(p.stem[8:]) <= 120)
decide = inventory["dispositions"]
for limit in [1, 2, 2.5, 4, 8]:
    decide.__globals__["FIXTURE_LIMIT"] = int(limit * 2**20)
    fate = decide(files, opened, named)
    keep = {p for p in fate if fate[p] == "fixture"}
    move = {p for p in fate if fate[p] == "move"}
    print(limit, len(keep), sum(size[p] for p in keep), len(move & pr), len(move & nightly))
PY
```
