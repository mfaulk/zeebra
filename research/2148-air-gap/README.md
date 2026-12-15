# #2148: the AIR chain call by phase and mechanism, against grobx

The finding is [`docs/research/2148-air-gap.md`](../../docs/research/2148-air-gap.md).

**Measured at:** Zeebra `b7ed49becd78e65acd5cc1cf56efdf688a6860bd` (`main`), 2026-12-15, on the
bench host (Threadripper PRO 5995WX) **without a reservation, beside other sessions' builds**
(load average 15–85): development figures. rustc 1.99.1, `--release --locked`, thin LTO, 16
codegen units, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`.

- `m34_matrix`, unmodified: SHA-256 `8dfa6fbb1183f40f…`.
- `m34_matrix` with the phase marks of `mark.py`, built with `CARGO_PROFILE_RELEASE_DEBUG=line-tables-only`
  and `--offline` (the patch adds `libc`, already in the lockfile): `af815a3ad322dd4c…`.
- grobx 0.202.1 at `0ac297af` through the #1909 probe
  ([`../1909-air-chain-attribution/probe/`](../1909-air-chain-attribution/probe/)), built with the
  driver's `Cargo.lock` and `rust-toolchain.toml` beside it: `be9e5a0dfa802e03…`.
- Inputs: the kept records `/buildcache/cargo-target/zeebra-1908/kept/poseidon2-air-chain-{1,2}@babybear.json`
  (read only). The probe's msolve-format inputs are the generators of the `request.json` that
  `comparand_arm --arm grobx --work-dir DIR` writes, converted by the one-liner below.

## Files

| File | What |
|---|---|
| `staged.jsonl.gz`, `summarize.py`, `staged.md` | `m34_matrix` replies, unstaged (`-wall`) and `--stages`, 1 and 8 workers, three each, plus one `--divmask` run a row; the medians and stage shares |
| `paired.sh`, `paired.jsonl.gz`, `ratios.py`, `ratios.md` | Zeebra's call, grobx plain F4 and grobx default interleaved in each repetition; ratios per repetition |
| `mark.py`, `phase_mark.rs.in` | the phase marks: a `CLOCK_MONOTONIC` stamp at every conventional F4 stage-clock boundary, written to `$ZB_PHASE_LOG` |
| `profile.sh`, `join.py` | one marked call under `perf record -k mono -e cycles:u` (no stacks: `perf_event_paranoid` is 2), each sample charged to the open phase and to a mechanism class |
| `c1-r1`, `c1-r2`, `c2-r1` `.phases.json` / `.profile.md` | the joined profiles: samples by phase and symbol class |
| `buckets.py`, `buckets.md` | the profiles grouped into the mechanisms the candidates act on; each column sums to the call |

## Reproduce

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-2148 RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
R=$PWD/research/2148-air-gap K=/buildcache/cargo-target/zeebra-1908/kept T=$CARGO_TARGET_DIR
cargo build -j16 --locked --release --example m34_matrix --example comparand_arm
# grobx probe
mkdir -p $T/probe && cp -r research/1909-air-chain-attribution/probe/. $T/probe/
cp tools/external/grobx-driver/{Cargo.lock,rust-toolchain.toml} $T/probe/
(cd $T/probe && CARGO_TARGET_DIR=$T/probe-target cargo build --release --offline)
# msolve-format inputs from the driver's request
for c in 1 2; do
  $T/release/examples/comparand_arm --catalog $K/poseidon2-air-chain-$c@babybear.json \
    --id poseidon2-air-chain-$c@babybear --workers 1 --arm grobx --tier discovery --wall-s 300 \
    --binary /buildcache/cargo-target/zeebra-1855-driver/release/grobx-driver --work-dir $T/gx/c$c
  python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); open(sys.argv[2],"w").write(",".join(d["variables"])+"\n"+str(d["modulus"])+"\n"+",\n".join(d["generators"])+"\n")' \
    $T/gx/c$c/request.json $T/chain$c.ms
done
$R/paired.sh $T/release/examples/m34_matrix $T/probe-target/release/grobx-probe $K $T paired.jsonl 3
python3 $R/ratios.py paired.jsonl
# the phase-marked build and profiles (one perf at a time)
mkdir $T/marked && git archive HEAD | tar -x -C $T/marked && python3 $R/mark.py $T/marked
(cd $T/marked && CARGO_TARGET_DIR=$T/marked-target CARGO_PROFILE_RELEASE_DEBUG=line-tables-only \
  cargo build -j16 --offline --release --example m34_matrix)
M=$T/marked-target/release/examples/m34_matrix
$R/profile.sh $M $K/poseidon2-air-chain-1@babybear.json poseidon2-air-chain-1@babybear c1-r1 $T/prof
$R/profile.sh $M $K/poseidon2-air-chain-2@babybear.json poseidon2-air-chain-2@babybear c2-r1 $T/prof
python3 $R/buckets.py $T/prof/c1-r1.phases.json $T/prof/c2-r1.phases.json
```

The staged records come from the unmodified binary with the `adaptive` arguments of
[`../1909-c-throughput/`](../1909-c-throughput/README.md) and `--stages` (`--divmask` for the
reducer-search counts).
