# #1805: M42 package R, the dispatcher beside its forced routes

The finding is [`docs/research/m42-r-row-sized-rules.md`](../../docs/research/m42-r-row-sized-rules.md).

**Measured at:** three binaries, each `examples/m34_matrix` built from a `git archive` of its
commit in an empty target directory with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --features research-sigf4 --example m34_matrix`
(rustc 1.99.1). The feature gives `--engine sig`, the forced signature arm.

| Commit | Records | Binary SHA-256 |
|---|---|---|
| `1e904d50` (`origin/main` `654fca59` plus the first scripts) | `runs-count` | `52bd7947…` |
| `4af52e3d` | `runs-first-team` | `5dcb891a…` |
| `eb17d871` | `runs-rules`, `runs-rules-32` | `c3335205…` |
| `9d2dadd9` | `runs-on` | `583c8ab2…` |

Bench host: Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB, Linux 7.3.3, 2026-12-10.

**Every figure here is a development read.** Each attempt is one process held to whole CCDs by
`taskset` (the `cpus` field of its record), with no reservation and not through
`tools/bench-job`: other sessions were building on the box throughout. A cell under 20 s is the
median of three attempts and a longer one is a single attempt. None of it is a publication
figure; the pinned read is #1805's remaining work.

At 07:08:52Z another session reserved CPUs 8–39. Records that overlapped it are not here (seven
w59 guard rows of `runs-count`, one panel cell), and `runs-rules-32`, `runs-on` and the
32-worker cells of `runs-count`'s panel rows were read afterwards on CPUs 0–7 and 40–63, which
every other session then shared. Compare an arm only with the arms of its own file. The
regret tables set every dispatcher arm beside the forced arms of `runs-count`, so a regret in
a later file also carries the difference between the sessions.

| File | What |
|---|---|
| `rows.py` | writes the row list: M40's 24 guard rows (regenerated with `m33_qualify` and the M34 Chandrasekhar generator), M41's seven panel rows and smaller rungs from package A's saved campaign records, and eight more permutation-model rows |
| `count.py` | `run` executes the cells and appends one JSON line per attempt; `tables` prints the regret, team and route tables. It exits 2 before a cell whose CPUs are not in the session's cpuset |
| `runs-*.jsonl.gz` | the attempts |
| `tables.md` | `count.py tables` over every file |

## Arms

| Arm | Command | Reads |
|---|---|---|
| `adaptive` | `--engine adaptive` | the dispatcher's call, its route and its team |
| `sig` | `--engine sig` | the signature engine forced, on the count as its team |
| `f4` | `--engine f4` | conventional F4 forced |
| `r26`, `r24` | `--team-by-work 67108864` or `16777216`, `--sparse-high-degree --resident-live-share` | the first form of the work-sized team, where a narrow input was also not `Small` |
| `rules` | `--team-by-work 16777216 --sparse-high-degree --resident-live-share` | the corrected work-sized team, same |
| `live` | `--resident-live-share` | the live-share switch alone, under `--memory-ceiling 64G` and no other limit |
| `on` | `--narrow-by-terms --sparse-high-degree --resident-live-share` | the three switches proposed |
| `off` | `--engine adaptive` | the dispatcher, interleaved with `rules` or `on` in the same file |
| `sig-same-session` | `--engine sig` | the forced signature arm interleaved with `on`; named apart so that the tables do not pool it with `sig` |

Guard rows run under M40's command line (a 300 s wall, default limits). Panel rows and rungs run
under the discovery tier's explicit limits (`tools/campaign_manifest.py flags --tier discovery`).
The `ceiling` set states `--wall-s 1740 --memory-ceiling 64G` and nothing else. A forced arm is
stopped at four times the dispatcher's call at the same count (at least 60 s): past that it is
not the fastest forced arm. The forced signature arm is `m34_matrix`'s direct call to the
signature engine, which is not option for option the engine the dispatcher configures; package
0's forced-route arms (#1803) replace it for the pinned read.

## Reproduce

```bash
D=/buildcache/cargo-target/zeebra-1805
python3 research/1805-row-sized-rules/rows.py --bin <generator examples> --inputs $D/inputs \
    --campaign <package A's campaign records> > rows.json
python3 research/1805-row-sized-rules/count.py run --binary <m34_matrix> --rows rows.json \
    --out runs-guard.jsonl --set guard --first-cpu 32
python3 research/1805-row-sized-rules/count.py tables research/1805-row-sized-rules/runs-*.jsonl.gz
```
