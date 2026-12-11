# #1874: a pair block's drops as marks, the split made exact, and the block re-read

The finding is
[`docs/research/1874-pairs-team-marks.md`](../../docs/research/1874-pairs-team-marks.md).

**Measured at:** the read at Zeebra `0d777ab6` (tag `measured/1874-pairs-team-marks`) against
`73c40399` (`main` after #1873, #1806's build), `m34_matrix` built `--release --locked --features
research-sigf4` from a `git archive` of each commit in its own empty target directory with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=thin
CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16` (rustc 1.95.0). SHA-256: `0d777ab6`
`c3f2f5c30c00b198…`, `73c40399` `2254a3aed9feed34…`. Two earlier iterations of the build were
read the same way: `eb2da2bf` (tag `measured/1874-pairs-team-marks-first`, binary hash not kept) and
`438a8a30` (`measured/1874-pairs-team-marks-second`, `c14d537b9486affb…`).

**Machine and mode:** a development laptop (Apple M4 Pro, 10 performance and 4 efficiency cores,
48 GiB, macOS), 2026-12-10, unpinned, with other sessions' builds on the machine for part of the
read. Every figure is a development figure: absolute seconds are not bench-host figures, and a
ratio is between arms interleaved in one read.

| File | What |
|---|---|
| `gen_records.py` | writes one catalog file per row from `research/1442-campaign/manifest.json`, with the commit's `sig_f4_study` |
| `run.sh` | one attempt: `m34_matrix --task gb --stages` under `/usr/bin/time -l`, killed by its PID past 600 s; appends the reply to `records.jsonl` |
| `read.sh` | every arm once a repetition on each row, arm order rotated by repetition (`CAND`, `BASE` from the environment) |
| `read-control.sh` | the binary control on bilinear 4×12: both binaries with the switch off and on |
| `table.py`, `stages.py` | the tables: medians per arm, and per stage counter |
| `profile.sh` | `sample` of one bilinear 4×12 run, 20 s from its fifth second (the profile behind `0d777ab6`) |
| `records-0d777ab6.jsonl`, `table-0d777ab6.md` | the read: three rows at 8 workers, `--engine sig`, five arms, three repetitions (45 attempts) |
| `records-control-0d777ab6.jsonl`, `control-stages.md` | the control: bilinear 4×12, four arms, three repetitions (12) |
| `records-438a8a30.jsonl`, `table-438a8a30.md` | the second iteration: six arms (also blocks of 128), three repetitions (54) |
| `records-eb2da2bf.jsonl`, `table-eb2da2bf.md` | the first iteration: six arms, stopped after two repetitions (35) |

Arms: `off` is the candidate without `--pairs-team`; `base-on` is `73c40399` with it (#1806's
build, blocks of sixteen); `onB` is the candidate with it and `ZEEBRA_PAIRS_BLOCK=B`. A record's
`block` field is that variable (`-` for unset); its `reply` is the `m34_matrix` reply.

## Reproduce

```sh
python3 research/1874-pairs-team-marks/gen_records.py "$PWD" <target>/release/examples rows \
    mq-dense-20-s20@m31 bilinear-4x12-s1@babybear mq-dense-20-s20@gf31
# put rows/ beside the scripts, then:
CAND=<0d777ab6's m34_matrix> BASE=<73c40399's m34_matrix> \
    bash research/1874-pairs-team-marks/read.sh 3 8 \
    mq-dense-20-s20@m31 bilinear-4x12-s1@babybear mq-dense-20-s20@gf31
python3 research/1874-pairs-team-marks/table.py records.jsonl
```
