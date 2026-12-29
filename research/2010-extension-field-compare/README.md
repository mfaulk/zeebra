# #2010: OpenF4, Zeebra and Singular on matched extension fields

The finding is
[`docs/research/2010-extension-field-compare.md`](../../docs/research/2010-extension-field-compare.md).

This directory is the instrument and the laptop stage. The timed read under the P620 budget has
not been taken; the recipe for it is below and runs unchanged.

## Files

| File | What |
|---|---|
| `manifest.json` | the frozen part: the three moduli #2006 admitted and the GF(31) control, each tied to its crate type; grevlex with x1 > … > xn; the two families with #2006's construction; the rungs; the held-out seed; and the SHA-256 of every one of the 60 fixture files |
| `fixtures.py` | `write DIR` generates the fixtures from the manifest; `check DIR` regenerates each and compares it with its frozen digest (exit 0, 1 or 2). The fixtures are not committed (2.3 MB); the digests are |
| `extfield_arm.rs` | one engine, one attempt, one cell, through `ZeebraSolver`, `OpenF4Solver::unverified` and `SingularSolver`. Copied into `examples/` to build |
| `run.py` | `run` climbs every ladder, one process an attempt, and checks every basis; `summarize` prints the tables |
| `test_run.py` | the manifest, the checks, the ladder and the summary over synthetic input; one live attempt when `EXTFIELD_ARM` is set |
| `laptop/` | the development read: `attempts.jsonl.gz` and `summary.md` |

## Fixtures

Generic random systems with a planted root, #2006's two shapes, at a seed #2006 never used. No
cryptographic structure. Each coefficient is uniform over the field's nonzero elements, drawn from
a SHA-256 counter stream keyed by `2010/<row>/<field>`, so any language regenerates the same bytes.

| Family | Rungs | Shape |
|---|---|---|
| `mq-n<n>-m<2n>` | n = 8, 10, …, 22 | every monomial of degree ≤ 2, constant set so the planted point is a root |
| `bilinear-<k>x<k>-m<2k+2>` | k = 4, 5, …, 10 | every product of one of the first k variables with one of the last k, every linear term, the planted constant |

Fields: `gf16` = GF(2)[t]/(t⁴ + t + 1) (`Gf16`), `gf256-0x11d` = GF(2)[t]/(t⁸ + t⁴ + t³ + t² + 1)
(`Gf256Mq`), `gf256-0x11b` = GF(2)[t]/(t⁸ + t⁴ + t³ + t + 1) (`Gf256`, AES), and the prime-field
control `gf31`. The coefficients differ by field; the shapes do not.

## Checks

`run.py` checks each completed basis itself, in the field the manifest names, with no engine
involved: monic, reduced, every generator reduces to zero modulo the basis, every S-pair not skipped
by the coprime criterion reduces to zero, and the planted point is a zero of every element. Then
`summarize` compares the canonical digest of every engine's basis on each cell. Singular is the
independent engine at `gf16`, `gf256-0x11d` and `gf31`; at `gf256-0x11b`, which Singular refuses,
the check is the script's arithmetic and the agreement of Zeebra and OpenF4.

## Laptop read

Run on the Apple M4 Pro laptop (10 performance and 4 efficiency cores, 48 GiB, macOS 15.7.3
arm64) on 2026-12-28 at Zeebra `771dfe82c0054b00020d3a10a093a34bae216d7a`, the `commit` in the
record's header (`dirty: false`). `extfield_arm` was built from that commit's library and this
directory's `extfield_arm.rs` with rustc 1.95.0, `--release`,
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16` (binary SHA-256
`7815c517e318cd357a2a3765168384620364e01c98417a7d409253b92bd9f9a9`). OpenF4 `7155c6ec`, serial
driver from `tools/external/provision-openf4.sh` (SHA-256
`13a830b39efef7850c613807d7246e7ffac0f8a0b888435bf7661e761915fb2a`, the binary #2006 measured).
Singular 4.4.1 (build 44105, Homebrew). The `laptop` plan: one worker, a 120 s wall, three
attempts a cell while one takes under 10 s, MQ to n = 20 and bilinear to k = 9. Zeebra's memory
ceiling was 16 GiB; nothing capped OpenF4 or Singular, since macOS gives the supervisor no RSS
reading. Unpinned, no clock control, no benchmark lock, and another agent may have been building
at the same time: every time is a development figure. The checks and the agreement are not.

An exploratory run at `e7693628` was stopped part way and not kept. It found two things fixed
before this run: a comparand's RSS ceiling made the supervisor refuse to start on macOS, and a
Zeebra attempt the parent killed past its deadline was typed `unattributed` instead of `timeout`.

```sh
S=$SCRATCH
D=research/2010-extension-field-compare
python3 -B $D/fixtures.py write $S/fx && python3 -B $D/fixtures.py check $S/fx
cp $D/extfield_arm.rs examples/extfield_arm.rs
RUSTC_WRAPPER= CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
    CARGO_TARGET_DIR=$S/t cargo build --release --example extfield_arm
EXTFIELD_ARM=$S/t/release/examples/extfield_arm python3 -B -m unittest discover -s $D -p 'test_*.py'
python3 -B $D/run.py run --plan laptop --arm $S/t/release/examples/extfield_arm \
    --fixtures $S/fx --out $S/laptop
gzip -9 -n -c $S/laptop/attempts.jsonl > $D/laptop/attempts.jsonl.gz
python3 -B $D/run.py summarize $D/laptop/attempts.jsonl.gz > $D/laptop/summary.md
```

On macOS `process_maxrss_bytes` is wait4's figure in bytes; on Linux the script converts KiB.

## Bench-host read (P620, not yet taken)

The `bench` plan is the whole ladder at one and eight workers under #2000's P620 budget at the
`discovery` tier: a 1,740 s solver wall and a 64 GiB ceiling an attempt. `run.py` puts each attempt
in a capped cgroup (`tools/attempt_cgroup.py`) when the probe passes, kills it at wall + 118 s if
the engine has not stopped itself, and stops each ladder at its first stop. Engines at eight
workers: Zeebra, and OpenF4 only through the `openmp` build. Singular is single-threaded and
records a refusal there.

```sh
. tools/external/env.sh
export ZEEBRA_MACHINE=p620 RUSTC_WRAPPER=
tools/external/provision-openf4.sh                     # serial driver, the one-worker arms
D=research/2010-extension-field-compare
cp $D/extfield_arm.rs examples/extfield_arm.rs
tools/bench-job build-lock -- cargo build --release --example extfield_arm
ARM=$(tools/pinned_store.py put "$CARGO_TARGET_DIR/release/examples/extfield_arm" | cut -d" " -f2)
python3 -B $D/fixtures.py write $SCRATCH/fixtures && python3 -B $D/fixtures.py check $SCRATCH/fixtures
python3 -B -m unittest discover -s $D -p 'test_*.py'
tools/benchlock.sh 2010-extfield taskset -c <reserved cores> \
    python3 -B $D/run.py run --plan bench --workers 1 --arm "$ARM" \
    --fixtures $SCRATCH/fixtures --out $D/p620
python3 -B $D/run.py summarize $D/p620 > $D/p620/summary.md
```

Then the eight-worker arms, after the `openmp` driver has been qualified:

```sh
ZEEBRA_EXT_PREFIX=$SCRATCH/openf4-omp tools/external/provision-openf4.sh openmp
# Qualify first: the openmp driver's bases must equal the serial driver's on the gf16 and
# gf256 rungs (#2006 section 5: addMultBase16 keeps its table in function-local statics).
ZEEBRA_OPENF4_DRIVER=$SCRATCH/openf4-omp/bin/openf4-driver \
    python3 -B $D/run.py run --plan bench --workers 8 --engines openf4 --arm "$ARM" \
    --fixtures $SCRATCH/fixtures --out $D/p620-omp
python3 -B $D/run.py run --plan bench --workers 8 --engines zeebra,singular --arm "$ARM" \
    --fixtures $SCRATCH/fixtures --out $D/p620
```

`summarize` compares the canonical basis digests across every stream it is given, so the openmp
qualification is `run.py summarize $D/p620 $D/p620-omp`: zero disagreeing cells. `--resume`
continues an interrupted stream without repeating finished cells. Compress each
`attempts.jsonl` to `.gz` before committing it.

Budget: every ladder stops at its first stop, so each climb (engine, family, field, workers)
spends at most one wall, 1,740 s plus the 118 s grace, on its stop. There are 22 climbs that run
at one worker (Singular refuses 0x11B) and 16 at eight. With the smaller rungs and their
repetitions that is at most about a day; the laptop's rungs grow 5 to 8 times a step, so most
climbs spend well under one wall below their stop.
