# A conversion-only ladder from frozen grevlex bases: declared, and read to D = 2,401 on a laptop (#1963)

**Verdict:** pending. The ladder is declared with its jobs and the seven rungs up to D = 2,401 are frozen and read on a laptop; every rung's pinned read is the bench host's and has not run.

**Measured at:** Zeebra `0ba50df0ea317f9f929267fc7fd656f718971fd4` (tag
`measured/1963-conversion-ladder`), 2026-12-24. grobx 0.202.2 `4062aef6`, `exact_reduction`,
through `tools/external/grobx-driver`. msolve did not run (§6). Apple M4 Pro (10 performance and 4
efficiency cores, 48 GB), macOS 15.7.3 arm64; Zeebra under rustc 1.95.0 and the grobx driver under
its pinned 1.99.1, both `--release` (thin LTO, 16 codegen units) from one `git archive`.
**Development figures, unpinned, laptop:** direct invocation on a shared machine at a one-minute
load of 2.3–19.7, and an 8-member attempt has 8 threads on 10 performance cores beside that load.
[Records, tables and reproduction](../../research/1963-conversion-ladder/README.md).

Figures quoted from earlier notes in §2 and §8 are those notes' own, at their commits, on the
bench host. Nothing here is compared with them as a ratio.

This is the laptop stage of #1963. It delivers the instrument (a conversion that starts from a
frozen grevlex basis, so the basis is outside the clock), the ladder's manifest, the frozen bases
of the rungs a laptop can hold, and a development read of those rungs. No laptop figure transfers
to the bench host, and no routing conclusion is drawn from one (§7).

## 1. The instrument

`m34_matrix --task lex --frozen-basis` (this branch, `examples/` only) takes a record's generators
as the reduced grevlex basis and runs no basis engine. The clock is `fglm_ns`, the wall around the
conversion call. `--task gb --write-basis FILE` writes the reduced basis a run computed, which
`manifest.py freeze` wraps as the frozen record. The reply carries `frozen_basis_sha256`, the
generators' own `reduced-basis-v1` digest, so an attempt that converted something other than the
pinned basis is recorded incomplete.

**The stage split, as the reply spells it.** The `--stages` reply's `fglm` object has:

| Asked for | Reply field | Exists |
|---|---|---|
| Operator construction | `operator_construction_ns` | yes |
| Sequence | `scalar_sequence_ns` | yes, a refinement of `dependence_ns` |
| Reconstruction | `scalar_reconstruction_ns` | yes, a refinement of `dependence_ns` |
| Certificate | `scalar_certificate_ns` | yes, a refinement of `dependence_ns` |
| Fallback | none | **no clock.** `wiedemann_fallback` names a reason and `route` the route that finished |
| The classical walk | `dependence_ns` less the three scalar clocks | derived (`Walk` in the tables) |

`dependence_ns` is the whole lex stage: the classical walk, or the scalar route with its
certificate, or both when a scalar attempt falls back. A fallback's cost is therefore inside
`Walk` and cannot be separated from a walk that was chosen outright. On every rung read here
the two are told apart by `wiedemann_products`: zero where the route was `Classical`.

## 2. The ladder as declared

`python3 research/1963-conversion-ladder/manifest.py ladder` prints it. Every bench-host job is
the discovery tier (1,800 s a cell, 64 GiB), three repetitions a cell with arms rotated, nine on
the held-out seed of each D, on whole CCDs at 1, 8, 16 and 32 members. 56 members are behind
`--members-56 REASON`, which makes the job a whole-box job, for after #1795 qualifies the arm.

| D | Row | Field | Status | grobx FGLM | msolve `-x 2` |
|--:|---|---|---|---|---|
| 2,187 | `pt-poseidon2-rf2-rp3-s0`, `-s2@koalabear` | KoalaBear | **read on the laptop** at 1 and 8; declared (`short`) | yes | yes |
| 2,187 | `pt-poseidon2-rf2-rp3-s3@koalabear` | KoalaBear | **read on the laptop**, nine pairs (held out); declared (`short-held`) | yes | yes |
| 2,187 | `pt-feistel-mimc-r7@w59` | 2⁶⁴ − 59 | **read on the laptop**; declared (`short`) | yes | refused: p ≥ 2³¹ |
| 2,401 | `pt-poseidon2-rf2-rp2-s0`, `-s2@goldilocks` | Goldilocks | **read on the laptop**; declared (`short`) | yes | refused: p ≥ 2³¹ |
| 2,401 | `pt-poseidon2-rf2-rp2-s1@goldilocks` | Goldilocks | **read on the laptop**, nine pairs (held out); declared (`short-held`) | yes | refused: p ≥ 2³¹ |
| 4,096 | `conv-katsura-13@wide64` | 2⁶⁴ − 353 | declared (`dense`) | yes | refused: p ≥ 2³¹ |
| 8,192 | `conv-katsura-14@wide64` | 2⁶⁴ − 353 | declared (`dense-14`) at 8, 16, 32. The forced walk is left out: it stopped at 64 GiB ([M42 W](m42-w-adoption.md) §1). One member and grobx are single attempts (`one-worker`, `comparand-long`) | yes | refused: p ≥ 2³¹ |
| 16,384 | `conv-katsura-15@wide64` | 2⁶⁴ − 353 | declared (`katsura-15`), single attempts at 16 and 32; never run | yes | refused: p ≥ 2³¹ |
| 16,807 | `pt-poseidon2-rf2-rp3-s0@goldilocks` | Goldilocks | declared (`top`) at 8, 16, 32. **One member does not fit the tier:** sequence 1,545 s and certificate 542 s on one thread ([M42 S](m42-s-adoption.md) §1); a single attempt records the stop (`one-worker`) | yes; a single attempt, since its conversion did not finish in the tier ([M42 A](m42-a-z0.md) §3.2) | refused: p ≥ 2³¹ |
| 16,807 | `pt-poseidon2-rf2-rp3-s1@goldilocks` | Goldilocks | declared (`top-held`), nine repetitions, conversion only: it has no base-field point | not planned | refused: p ≥ 2³¹ |
| 19,683 | `feistel-mimc-r9@w59` | 2⁶⁴ − 59 | declared (`sparse`), nine repetitions: the confirmation rung | yes; a single attempt first, it has never been read | refused: p ≥ 2³¹ |
| 20,000 | `wdns-4-10@m31`, `wdnr-4-10@m31` | 2³¹ − 1 | declared (`chain`) | yes | yes, a single attempt at 8 |
| 46,656 | `wd-6-6@m31` | 2³¹ − 1 | declared (`chain`) | yes | yes, a single attempt at 8 |
| 59,049 | `feistel-mimc-r10@w59` | 2⁶⁴ − 59 | declared (`above`), discovery tier, one attempt at 32 | yes | refused: p ≥ 2³¹ |
| 117,649 | `poseidon2-rf2-rp4-s0@goldilocks` | Goldilocks | declared (`above`). **Does not fit:** its basis is forecast at 360 GiB, over the selected tier's 256 GiB, so it cannot be frozen; its conversion is forecast at 12.3 h ([forecast](quotient-117649-forecast.md)) | refused: grobx converts by FGLM up to D = 65,535 and runs F4 in lex above | refused: p ≥ 2³¹ |

- **The chain rows are at 2³¹ − 1, not at 65,537** where #1039 read them: `m34_matrix`
  instantiates no ring at 65,537. They are generated by `lex_pipeline --family NAME --input-only`.
- No forced route is planned at D ≥ 16,807 or on Katsura-14: a forced classical walk there runs
  to the wall or the memory limit in every cell.
- Comparand limits are recorded in each manifest's `context.refused`: grobx takes p < 2⁶⁴ and
  converts by FGLM up to D = 65,535; msolve 0.12.0's `-x 2` takes p < 2³¹.

## 3. Frozen bases, verified

Each basis was computed twice by `m34_matrix --task gb --write-basis`, at 8 workers and then at
1, and the two files compared byte for byte. grobx's reduced grevlex basis of the same input was
then compared by `reduced-basis-v1` digest, and the staircase counted in Python from the leading
monomials.

| Row | D | Elements | Terms | Record (MiB) | Basis digest | Two generations | Staircase | grobx |
|---|--:|--:|--:|--:|---|---|--:|---|
| `pt-poseidon2-rf2-rp3-s0@koalabear` | 2,187 | 695 | 1,163,837 | 122.6 | `419d0fb27d671f16…` | same bytes | 2,187 | same digest |
| `pt-poseidon2-rf2-rp3-s2@koalabear` | 2,187 | 695 | 1,163,837 | 122.6 | `ef52e262bb7b7d01…` | same bytes | 2,187 | same digest |
| `pt-poseidon2-rf2-rp3-s3@koalabear` | 2,187 | 695 | 1,163,837 | 122.6 | `16e3252b467c1ec1…` | same bytes | 2,187 | same digest |
| `pt-feistel-mimc-r7@w59` | 2,187 | 7 | 40 | 0.0 | `ba3947851739f416…` | same bytes | 2,187 | same digest |
| `pt-poseidon2-rf2-rp2-s0@goldilocks` | 2,401 | 335 | 627,469 | 54.1 | `7999b57a5f53b338…` | same bytes | 2,401 | same digest |
| `pt-poseidon2-rf2-rp2-s1@goldilocks` | 2,401 | 335 | 627,469 | 54.1 | `beda48ac5fd85477…` | same bytes | 2,401 | same digest |
| `pt-poseidon2-rf2-rp2-s2@goldilocks` | 2,401 | 335 | 627,469 | 54.1 | `f4daef962f302fb0…` | same bytes | 2,401 | same digest |

- On the KoalaBear rows the two generations took different basis routes (`Shipping(SparseCubic)`
  at 8 workers, `Signature` at 1) and wrote the same bytes.
- The records are not committed (531 MiB for the seven). The pins are
  `research/1963-conversion-ladder/bases.json`, and the command is in the README. `freeze` fails
  on a later generation with another digest and `plan` refuses files that are not the pin.

## 4. Lex bases agree, before any ratio

All 330 attempts completed. On each of the seven rows every attempt has one lex digest: Zeebra
from the frozen basis by its default and by each forced route, Zeebra's point task from the row,
and grobx, at 1 and at 8 (30 attempts a row, 90 on a held-out row;
[`tables.md`](../../research/1963-conversion-ladder/tables.md) §2). The 44 attempts of the first
run (§6) agree with them.

## 5. Conversion alone, on the laptop

Median seconds from the frozen basis by the default conversion; n = 3, or 9 on the held-out seed.
`Walk` and `Other` are derived (§1). Peak RSS is the process's `ru_maxrss` and includes reading
the frozen record, which alone peaks at 1.96 GiB (KoalaBear) and 0.73 GiB (Goldilocks).

| D | Row | Members | n | Conversion | Route | Construction | Sequence | Reconstruction | Certificate | Walk | Other | Peak RSS (GiB) |
|--:|---|--:|--:|--:|---|--:|--:|--:|--:|--:|--:|--:|
| 2,187 | `…rp3-s0@koalabear` | 1 | 3 | 4.905 | Classical | 1.201 | 0 | 0 | 0 | 3.645 | 0.062 | 3.65 |
| 2,187 | `…rp3-s0@koalabear` | 8 | 3 | 1.294 | Wiedemann | 0.053 | 0.792 | 0.027 | 0.387 | 0.001 | 0.034 | 1.96 |
| 2,187 | `…rp3-s2@koalabear` | 1 | 3 | 4.913 | Classical | 1.201 | 0 | 0 | 0 | 3.651 | 0.062 | 3.73 |
| 2,187 | `…rp3-s2@koalabear` | 8 | 3 | 1.283 | Wiedemann | 0.053 | 0.787 | 0.027 | 0.380 | 0.001 | 0.034 | 1.96 |
| 2,187 | `…rp3-s3@koalabear` (held out) | 1 | 9 | 4.920 | Classical | 1.206 | 0 | 0 | 0 | 3.654 | 0.071 | 3.84 |
| 2,187 | `…rp3-s3@koalabear` (held out) | 8 | 9 | 1.270 | Wiedemann | 0.054 | 0.784 | 0.027 | 0.375 | 0.001 | 0.034 | 1.96 |
| 2,187 | `pt-feistel-mimc-r7@w59` | 1 | 3 | 0.090 | Wiedemann | 0.001 | 0.030 | 0.042 | 0.017 | 0.000 | 0.001 | 0.01 |
| 2,187 | `pt-feistel-mimc-r7@w59` | 8 | 3 | 0.091 | Wiedemann | 0.001 | 0.031 | 0.042 | 0.017 | 0.000 | 0.001 | 0.01 |
| 2,401 | `…rp2-s0@goldilocks` | 1 | 3 | 4.796 | Wiedemann | 0.019 | 3.669 | 0.046 | 1.052 | 0.000 | 0.010 | 0.73 |
| 2,401 | `…rp2-s0@goldilocks` | 8 | 3 | 1.302 | Wiedemann | 0.020 | 0.849 | 0.047 | 0.380 | 0.000 | 0.011 | 0.73 |
| 2,401 | `…rp2-s1@goldilocks` (held out) | 1 | 9 | 4.919 | Wiedemann | 0.020 | 3.775 | 0.047 | 1.065 | 0.000 | 0.011 | 0.73 |
| 2,401 | `…rp2-s1@goldilocks` (held out) | 8 | 9 | 1.305 | Wiedemann | 0.020 | 0.847 | 0.047 | 0.381 | 0.000 | 0.011 | 0.73 |
| 2,401 | `…rp2-s2@goldilocks` | 1 | 3 | 4.849 | Wiedemann | 0.020 | 3.715 | 0.046 | 1.056 | 0.000 | 0.011 | 0.73 |
| 2,401 | `…rp2-s2@goldilocks` | 8 | 3 | 1.295 | Wiedemann | 0.020 | 0.843 | 0.047 | 0.374 | 0.000 | 0.011 | 0.73 |

- **Where the time is.** On the Poseidon2 rows' scalar route the sequence is 61–77% of the
  conversion and the certificate 22–30%. With 8 members the sequence takes 0.22–0.23 of its
  one-member time at Goldilocks and the certificate 0.35–0.36. On the sparse rung the
  reconstruction is the largest stage (0.042 s of 0.090 s).
- **KoalaBear at one member takes the classical walk** (`wiedemann_fallback: DenseOperator`, no
  products): the rule sends it there, it is not a failed scalar attempt. At 8 it takes the scalar
  route. The forced scalar route at one member is 0.94 of the default on all three seeds
  (tables §4). That is a laptop figure and not a routing read (§7).
- **The sparse rung does not use the team:** 0.090 s at 1 and 0.091 s at 8.
- **At 8 members the process peak is the read of the record,** not the conversion: 1.96 GiB and
  0.73 GiB are the read-alone peaks. The conversion's own peak is not separable on macOS.
- **The point task's conversion is the same conversion.** From the row, with the basis in the
  clock, its `fglm_ns` is 0.99–1.01 of the frozen-basis conversion at Goldilocks and at one member
  on KoalaBear, and 1.06–1.08 at 8 members on KoalaBear (tables §5). The basis is 12.1 s at 1 and
  3.0 s at 8 on KoalaBear, 4.1 s and 0.9 s at Goldilocks.

## 6. The comparands

**grobx takes no basis.** Its driver takes generators and an order. With `order: lex` it computes
a grevlex basis, converts by FGLM, and reports the two phases apart; its conversion clock here is
that report's `find` + `change`. The records give it each row's own generators
(`--comparand-from row`). Its reduced grevlex basis of those generators is the frozen basis by
digest (§3), so both engines convert the same basis.

| D | Row | Threads | n | grobx conversion (s) | Its grevlex (s) | Peak RSS (GiB) | Zeebra ÷ grobx, same count |
|--:|---|--:|--:|--:|--:|--:|---|
| 2,187 | `…rp3-s0@koalabear` | 1 | 3 | 3.098 | 8.9 | 0.52 | 1.583 [1.471, 1.584] |
| 2,187 | `…rp3-s0@koalabear` | 8 | 3 | 3.110 | 7.7 | 0.55 | 0.414 [0.406, 0.418] |
| 2,187 | `…rp3-s2@koalabear` | 1 | 3 | 3.113 | 8.9 | 0.53 | 1.598 [1.568, 1.946] |
| 2,187 | `…rp3-s2@koalabear` | 8 | 3 | 3.143 | 7.7 | 0.55 | 0.406 [0.404, 0.415] |
| 2,187 | `…rp3-s3@koalabear` (held out) | 1 | 9 | 3.135 | 9.0 | 0.54 | 1.562 [1.487, 1.577] |
| 2,187 | `…rp3-s3@koalabear` (held out) | 8 | 9 | 3.257 | 7.7 | 0.56 | 0.402 [0.374, 0.411] |
| 2,187 | `pt-feistel-mimc-r7@w59` | 1 | 3 | 11.905 | 0.0 | 0.10 | 0.008 [0.008, 0.008] |
| 2,187 | `pt-feistel-mimc-r7@w59` | 8 | 3 | 11.863 | 0.0 | 0.10 | 0.008 [0.008, 0.008] |
| 2,401 | `…rp2-s0@goldilocks` | 1 | 3 | 79.115 | 46.6 | 0.42 | 0.061 [0.061, 0.061] |
| 2,401 | `…rp2-s0@goldilocks` | 8 | 3 | 79.199 | 12.7 | 0.46 | 0.016 [0.016, 0.017] |
| 2,401 | `…rp2-s1@goldilocks` (held out) | 1 | 9 | 80.404 | 47.8 | 0.43 | 0.061 [0.060, 0.062] |
| 2,401 | `…rp2-s1@goldilocks` (held out) | 8 | 9 | 82.286 | 12.7 | 0.47 | 0.016 [0.015, 0.022] |
| 2,401 | `…rp2-s2@goldilocks` | 1 | 3 | 79.527 | 46.4 | 0.43 | 0.061 [0.060, 0.061] |
| 2,401 | `…rp2-s2@goldilocks` | 8 | 3 | 80.569 | 12.7 | 0.46 | 0.016 [0.016, 0.016] |

- **grobx's conversion does not move with its thread count** on any row, so its fastest count is
  not a meaningful choice here: the two counts are within 4% of each other everywhere (tables §6,
  *Fastest count against fastest count*).
- At one member Zeebra's default conversion is 1.56–1.60 of grobx's on KoalaBear. At 8 it is
  0.40–0.41. Peak RSS is not comparable: Zeebra's includes parsing a 123 MiB record.
- grobx's Goldilocks conversion is about 80 s on this machine, against the 24.5 s the bench host
  read at the same D in M42. That is one more reason these ratios are not a standing.

**Given the frozen basis as its generators, grobx spends far longer before it converts.** A first
run did that and was stopped after 44 attempts. One attempt a cell:

| Row | Threads | Grevlex from the frozen basis (s) | Grevlex from the row (s) | FGLM, frozen / row (s) |
|---|--:|--:|--:|---|
| `…rp3-s0@koalabear` | 1 / 8 | 98.3 / 47.5 | 8.9 / 7.7 | 3.75 / 3.10; 3.24 / 3.11 |
| `…rp2-s0@goldilocks` | 1 / 8 | 426.3 / 143.3 | 46.6 / 12.7 | 82.3 / 79.1; 83.8 / 79.2 |

Its FGLM clock is the same either way, so the bench-host jobs should give it the row
(`--comparand-from row`). At D = 16,807 the other choice would not fit the tier.

**msolve did not run.** The installed binary is Homebrew's 0.11.0. It has no `-x` flag (it prints
its usage and exits 1), and on a Goldilocks input it prints `characteristic must be 0 or < 2^31`
and exits 1. main expects 0.12.0, and nothing was installed or upgraded. The `msolve-lex` arm is
planned for the KoalaBear rows and the chains and passes `bench-job`'s validation; it has never
run, and its lex digest has not been compared with Zeebra's.

## 7. What is not concluded

- **No routing conclusion.** On these rungs the forced scalar route was as fast as the forced
  walk or faster in every cell, the one where the default takes the walk included (KoalaBear at
  one member, 0.94 of the default). Route ranking is machine-specific: it has differed between
  this laptop and the bench host on other rows, and the rule is tuned on the bench host
  ([M42 W](m42-w-adoption.md)). The forced-route columns are in the tables so that the bench-host
  read can be laid beside them, not to choose a route.
- **No standing against grobx.** The ratios in §6 are laptop development figures at two small D,
  on NEON, unpinned, beside another session's builds. grobx's own conversion at D = 2,401 took
  about three times here what M42 read on the bench host.
- **Nothing above D = 2,401.** No Katsura, chain, D = 16,807 or sparse rung was frozen or read.
- **Nothing at 16, 32 or 56 members,** and no whole-CCD placement.
- **No memory figure for the conversion alone.** macOS gives the process peak only.
- **msolve:** nothing.

## 8. What remains

The bench host, at the commit it is run from (`C`). Build once, then one job at a time:

```sh
C=$(git rev-parse HEAD); B=/buildcache/cargo-target/zeebra-1963; R=$PWD
D=research/1963-conversion-ladder
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
mkdir -p $B/src $B/bin && git archive "$C" | tar -x -C $B/src
tools/bench-job quiet-needed                    # exit 1 = no job a build would hold
(cd $B/src && CARGO_TARGET_DIR=$B/z $R/tools/bench-job build-lock -- cargo build --release --locked \
    --features research-sigf4 --example m34_matrix --example lex_pipeline --example sig_f4_study)
(cd $B/src/tools/external/grobx-driver && CARGO_TARGET_DIR=$B/grobx \
    $R/tools/bench-job build-lock -- cargo build --release --locked)
cp $B/z/release/examples/{m34_matrix,lex_pipeline,sig_f4_study} $B/grobx/release/grobx-driver $B/bin/
MSOLVE=$(command -v msolve)                     # 0.12.0, as tools/external/provision.sh installs it

# For each JOB of: short short-held dense dense-14 sparse chain top top-held
#                  comparand-long one-worker katsura-15 above
python3 $D/manifest.py freeze --job $JOB --matrix $B/bin/m34_matrix --bin $B/bin \
    --grobx $B/bin/grobx-driver --out $B/frozen --commit "$C" --workers 32,16 --write-pins
python3 $D/manifest.py plan --job $JOB --mode publication --matrix $B/bin/m34_matrix \
    --grobx $B/bin/grobx-driver --msolve "$MSOLVE" --frozen $B/frozen --inputs $B/inputs \
    --comparand-from row --commit "$C" --agent "$(scripts/agent/zb-claim.sh id)" > $B/$JOB.json
python3 $D/manifest.py check $B/$JOB.json
tools/bench-job submit $B/$JOB.json             # prints the job id
tools/bench-reserve.sh reserve
setsid nohup tools/bench-job run <job-id> > /buildcache/bench-jobs/<job-id>.log 2>&1 < /dev/null &
tools/bench-job status <job-id>
tools/bench-reserve.sh release

python3 $D/tables.py extract /buildcache/bench-jobs/<job-id>... --out $D/records-bench.jsonl.gz
python3 $D/tables.py tables $D/records-bench.jsonl.gz > $D/tables-bench.md
```

- `freeze --write-pins` adds each new rung's pin to `bases.json`; commit it with the records. The
  seven laptop rungs are already pinned, and `freeze` on the bench host must reproduce them.
- `--grobx` on `freeze` is the second-engine check. Leave it off for D = 16,807, where grobx's
  basis took 628 s, if the hours are short, and say so.
- 56 members, after #1795 qualifies the arm: add
  `--members-56 '#1795 …' --cpus 0-63,120-127 --park 56-63,120-127` (the values
  `tools/bench_placement.py plan --workers 1,8,16,32,56 --leave-ccds 1` prints) inside a window
  declared with `tools/bench-job window declare`.

**Not verified here:** `plan` for any rung above D = 2,401, which needs that rung's frozen basis;
`submit`, `run`, `build-lock`, `reserve`, placement on the real topology and the whole-box window,
none of which runs on macOS; `extract` against a real journal; the `msolve-lex` arm against a
real `msolve -x 2`. Verified: every rung's input generates and `m34_matrix` instantiates its
ring; the bench forms of `short` and `short-held` over the laptop's frozen rungs, with and
without 56 members, pass `bench-job`'s validation in publication mode against a synthetic
topology of the bench host's shape (324, 333 and 384 attempts).

### Hours on the bench host

About **23 hours** of bench-host wall for the whole ladder at 1, 8, 16 and 32: about 20 hours of
jobs, 2 hours of freezing and under half an hour of builds. The jobs' own budgets cap it at 61
hours. The basis of each line:

| Job | Attempts | Expected (h) | Budget (h) | From |
|---|--:|--:|--:|---|
| `short` | 324 | 1.5 | 4 | this note's cells, with M42's bench-host basis (17.5–26 s) and grobx (6.5 s, 24.5 s) in place of the laptop's |
| `short-held` | 333 | 1.5 | 4 | the same |
| `dense` | 54 | 2 | 6 | Katsura-13: default 100, 18 and 13 s at 1, 8 and 16; forced walk 331, 155 and 128 s; grobx about 240 s at 8, derived from 150.5 s ÷ 0.63 ([M42 W](m42-w-adoption.md) §4, [M42 A](m42-a-z0.md) §3.2) |
| `dense-14` | 18 | 1.7 | 6 | Katsura-14: 123 s at 8; its basis time at this field is not in a note and is guessed at 5–10 min |
| `sparse` | 72 | 0.2 | 3 | 6.9 s a conversion at every count ([M42 A](m42-a-z0.md) §3.2) |
| `chain` | 90 | 3 | 10 | #1039's pipeline totals at 65,537 (148 s and 11 s for Zeebra, 5 s and 417 s for grobx); never read at 2³¹ − 1 or as a conversion |
| `top` | 18 | 1.5 | 6 | 211–213 s a conversion at 16 and 32, basis 112–172 s ([M42 S](m42-s-adoption.md), M42 §13.3) |
| `top-held` | 27 | 1.8 | 8 | the same, conversion only |
| `comparand-long` | 15 | 4 | 6 | six grobx and three msolve attempts that may each run to the 1,800 s wall; grobx at D = 16,807 will |
| `one-worker` | 2 | 1 | 2 | D = 16,807 at one member stops at the wall (2,090 s needed) |
| `katsura-15` | 3 | 1.5 | 3 | never run; 8× Katsura-14 by D³ is about 1,000 s a conversion |
| `above` | 2 | 0.6 | 3 | Feistel-MiMC r10 by D² from r9 is about a minute; grobx may run to the wall. R_P = 4 cannot be frozen |

- **Largest unknowns:** the chains (no conversion-only read exists), every grobx cell above
  D = 2,401 but Katsura-13, and the grevlex bases of Katsura-14 and Katsura-15 at 2⁶⁴ − 353.
  Katsura-15's basis may not fit the tier; if it does not, the rung is recorded as not frozen.
- **Reading the frozen record costs memory.** The laptop's read-alone peak is 13.5–16× the
  record's size. By the term counts above a D = 16,807 basis is about 30 million terms, a record
  of about 2.6 GiB and a read peak of 35–40 GiB, before the conversion starts. That is a
  high-water mark and not live memory, and `pre_call_peak_rss_bytes` reports it apart from the
  call's peak on Linux. If it does not fit beside the conversion, the record format is the thing
  to change, in `examples/`.
- 56 members would add one count to the Zeebra arms of `dense`, `dense-14`, `top`, `sparse` and
  `chain`: about 3 more hours, in a whole-box window.

Then: this note's verdict, the stage split by D and by count on pinned figures, and the
comparison with grobx and msolve at each engine's fastest count.
