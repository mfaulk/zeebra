# #1908: M43 package A, Z0 and the panel at equal counts

The finding is [`docs/research/m43-a-z0.md`](../../docs/research/m43-a-z0.md), which declares the
rows, the arms and the clocks before any timing (its §1).

**Measured at:** Zeebra `9b61b171` (tag `measured/1908-z0`): `examples/m34_matrix` and
`examples/comparand_arm` built from a `git archive` of that commit in an empty target directory
with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked -j24` (rustc 1.99.1;
SHA-256 `61f7bcd6325621e30eeca157622b8a718949c6ef24d688bff03cd03929e4da36` and
`58ac8f0976b1b8ec7c5bc42dc420cf37e3310835d919640ea24bde37ff29790a`). The generators
(`sig_f4_study` `bd4e96ed…`, `m33_qualify` `b343fca2…`) are the same archive built with
`--features research-sigf4` in a second empty directory. grobx 0.202.1 `0ac297af` is M40 package
A's driver build (SHA-256 `9d23bd71…`, the copy `bench-job` kept in job `3b06be59c36a`); msolve
0.11.0 is the provisioned binary (`557470de…`). Both are M42's pins
([`../1804-z0/README.md`](../1804-z0/README.md)).

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
2026-12-12/13 UTC, every job through `tools/bench-job` on CCDs 1–4 (CPUs 8–39, reserved with
`tools/bench-reserve.sh reserve 1,2,3,4`), an attempt on the first *w* of them with the SMT
siblings idle. **Dev mode**: publication mode's start conditions did not hold
(`bench_contamination.py check --mode publication` refused on load and compilers), and three
other packages built and read on the other four CCDs all session. Absolute figures are *beside
other sessions*; a ratio inside one job is paired by repetition.

| File | What |
|---|---|
| `manifest.py` | writes the inputs and the `bench-job` manifest of one job |
| `tables.py` | `extract` (one line an attempt) and `tables` |
| `records.jsonl.gz`, `tables.md` | the read |

**Clocks.** Zeebra's `call_ns`; grobx's `solve_ns` and msolve's F4 `overall(elapsed)`, read from
the log `comparand_arm --work-dir` keeps for each attempt. The arm's own `call_ns` is the
comparand's process wall, which on grobx includes the driver's digest of the basis; it is in the
records as `process_call_ns` and enters no table.

**Inputs.** Generated rows come from the commit's generators (`--bin`). The MinRank and AIR chain
rows need a fixture or an export, so their catalog records are the ones earlier jobs hold under
`/buildcache/bench-jobs/<job>/inputs/` (`--kept`, one `<row id>.json` each); every record is
checked against the campaign manifest's frozen identity before it is used.

## Reproduce

```sh
W=/buildcache/cargo-target/zeebra-1908    # the archive's two target directories, kept records, scratch
python3 research/1908-z0/manifest.py planted --commit 9b61b17146f98443ad2b1c0fb4346b9183c4b0ba \
    --zeebra $W/target/release/examples/m34_matrix --runner $W/target/release/examples/comparand_arm \
    --grobx $W/comparands/grobx-driver --msolve "$(command -v msolve)" \
    --bin $W/target-sigf4/release/examples --kept $W/kept --work $W/work \
    --agent "$(scripts/agent/zb-claim.sh id)" --budget-s 3700 --mode dev > job.json
tools/bench-reserve.sh reserve 1,2,3,4
tools/bench-job submit job.json && TMPDIR=$W/tmp tools/bench-job run <job id>
tools/bench-reserve.sh release
python3 research/1908-z0/tables.py extract /buildcache/bench-jobs/<job>... --out records.jsonl.gz
python3 research/1908-z0/tables.py tables records.jsonl.gz > tables.md
```

`--budget-s` is the journal's budget of child wall, charged ahead by one attempt's cap (the
tier's 30 minutes plus the kill grace), so it is the wall the job may spend plus one cap. The
jobs and their ids are in `tables.md` §0.

`planted` is one of eight fixed jobs (`manifest.py --help` lists them). Two more take their rows
from the command line: `guards --guard-job <an M42 guard job's directory> --label <name>` reads
M40's guard rows from that job's inputs, and `probe --row <manifest row id> --workers 16,32
--arms zeebra,grobx,msolve [--tier selected] --label <name>` reads one or more campaign rows
(the AIR chain, msolve on MQ-14, MinRank d=2 q = 10 and d=3 q = 9 here).
