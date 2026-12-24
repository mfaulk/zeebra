# #1963: a conversion-only ladder, laptop stage

The note is
[`docs/research/1963-conversion-ladder.md`](../../docs/research/1963-conversion-ladder.md).
This directory declares the whole ladder, pins the frozen grevlex bases of its rungs up to
D = 2,401, and holds the laptop's development run of those rungs. The pinned read of every rung
is the bench host's and has not run.

**Measured at:** Zeebra `0ba50df0` (tag `measured/1963-conversion-ladder`), 2026-12-24.
Every binary was built from one `git archive` of that commit, outside the checkout, with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked` (rustc 1.95.0; thin LTO,
16 codegen units). grobx 0.202.2 `4062aef6` runs through `tools/external/grobx-driver` at that
commit, built with `--release` under its pinned rustc 1.99.1. Apple M4 Pro (10 performance and 4
efficiency cores, 48 GB), macOS 15.7.3 arm64. **Development figures:** direct invocation,
unpinned, on a machine another session was building on (one-minute load 2.3–19.7 over the
runs). An 8-member attempt has 8 threads on 10 performance cores beside that load.

| File | What |
|---|---|
| `manifest.py` | `ladder` prints the declared ladder; `freeze` computes a rung's grevlex basis twice and pins it; `plan` writes one `tools/bench-job submit` manifest for a job; `check` validates one with `bench-job`'s own `validate` |
| `bases.json` | the pins: each frozen rung's input digest, basis digest, element and term counts |
| `run.py` | runs a manifest by direct invocation where `bench-job` cannot run: `bench-job`'s plan and arm rotation, no pinning; peak RSS from `wait4` |
| `tables.py` | `extract` (bench-job journals to records), `tables` (records to `tables.md`) |
| `records.jsonl.gz` | the laptop run's 330 attempts, one line each: cell, digest, clocks, peak RSS, the whole Zeebra reply or grobx's report |
| `tables.md` | `tables.py tables records.jsonl.gz` |
| `records-comparand-frozen.jsonl.gz`, `tables-comparand-frozen.md` | a first, stopped run of 44 attempts in which grobx was given the frozen basis as its generators (below) |
| `freeze.jsonl` | `freeze`'s report lines for the seven laptop rungs |

## The ladder and its jobs

`python3 manifest.py ladder` prints every rung with its field, its job, its member counts, which
comparand takes it and whether its basis is pinned. A job is one `bench-job` manifest:

| Job | Rungs | Members | Repetitions | Arms |
|---|---|---|--:|---|
| `laptop`, `laptop-held` | D = 2,187 and 2,401; the held-out seed of each | 1, 8 | 3; 9 | all four Zeebra arms; grobx at 1 and 8 |
| `short`, `short-held` | the same rungs on the bench host | 1, 8, 16, 32 | 3; 9 | all four Zeebra arms; grobx at 1, 8, 16, 32 (held: 8, 16); msolve on KoalaBear |
| `dense` | Katsura-13 | 1, 8, 16, 32 | 3 | all four Zeebra arms; grobx at 8, 16 |
| `dense-14` | Katsura-14 | 8, 16, 32 | 3 | `zeebra-lex`, `zeebra-point` |
| `sparse` | Feistel-MiMC, 9 rounds (held out) | 1, 8, 16, 32 | 9 | `zeebra-lex`, `zeebra-point` |
| `chain` | the three weighted chains at 2³¹ − 1 | 1, 8, 16, 32 | 3 | `zeebra-lex`, `zeebra-point`; grobx at 8, 16 |
| `top`, `top-held` | Poseidon2 R_P = 3 at Goldilocks, D = 16,807 | 8, 16, 32 | 3; 9 | `zeebra-lex` (`top`: and `zeebra-point`) |
| `comparand-long` | Katsura-14, D = 16,807, the sparse rung, the chains | 8 | 1 | `zeebra-lex`; grobx at 8 and 16 on the first three; msolve at 8 on the chains |
| `one-worker` | Katsura-14, D = 16,807 | 1 | 1 | `zeebra-lex` |
| `katsura-15` | Katsura-15 | 16, 32 | 1 | `zeebra-lex`; grobx at 8 |
| `above` | Feistel-MiMC 10 rounds; Poseidon2 R_P = 4 | 32 | 1 | `zeebra-lex`; grobx at 8 where it converts by FGLM |

Every job but the laptop's is the discovery tier (1,800 s a cell, 64 GiB) on whole CCDs
(`run.placement: whole-ccd`, CPUs 8-39). `--members-56 REASON --cpus … --park …` adds a 56-member
count to the Zeebra arms and makes the job a whole-box job; it is for after #1795 qualifies that
arm.

## Arms

Arm order is rotated one place per repetition.

| Arm | Command | Clock |
|---|---|---|
| `zeebra-lex` | `m34_matrix --task lex --frozen-basis --stages --engine adaptive`, the tier's limits, `--wiedemann-workers {workers}`, on the frozen record | `fglm_ns`: the conversion alone |
| `zeebra-lex-wiedemann`, `-classical` | the same with `--conversion wiedemann` or `classical` | the same |
| `zeebra-point` | `m34_matrix --task point --stages --engine adaptive` on the row itself | `call_ns`, with `grevlex_ns`, `fglm_ns` and `search_ns` inside it |
| `grobx-lex-tN` | `grobx-driver` with `order: lex`, `exact_reduction`, digest only, N threads | `find` + `change` of its report's FGLM line; its grevlex phase beside it |
| `msolve-lex` | `msolve -x 2 -l 2 -v 2 -t {workers}` | the second `overall(elapsed)` of its log |

- **Stage split.** The reply's `fglm` object has `operator_construction_ns` and `dependence_ns`,
  and three clocks that refine `dependence_ns`: `scalar_sequence_ns`, `scalar_reconstruction_ns`
  and `scalar_certificate_ns`. There is no clock for a fallback: the reply names its reason
  (`wiedemann_fallback`) and the route that finished (`route`). The tables' `Walk` is
  `dependence_ns` less the three scalar clocks; `Other` is `fglm_ns` less construction and
  dependence.
- **Peak RSS.** `m34_matrix` reports none on macOS, so the laptop's is the process's `ru_maxrss`.
  It includes reading the frozen record, which `freeze` measures alone
  (`frozen_read_peak_rss_bytes`: 1.96 GiB for a KoalaBear rung's 123 MiB record). On Linux the
  reply carries `pre_call_peak_rss_bytes` and `call_peak_rss_bytes`, and `bench-job` the cgroup
  peak.
- **Memory ceiling in force.** No arm passes `--memory-ceiling`. The ceiling is the job's
  `rss_bytes`: 24 GiB on the laptop, the tier's 64 GiB on the bench host, with the tier's
  admission flags (`tools/campaign_manifest.py flags`) on every Zeebra arm.

## Frozen bases

`freeze` generates a rung's input, computes its reduced grevlex basis with
`m34_matrix --task gb --write-basis` twice (here at 8 workers, then at 1), requires the two files
to be the same bytes and the same `reduced-basis-v1` digest, counts the staircase in Python where
D ≤ 5,000, and with `--grobx` requires grobx's reduced grevlex basis of the same input to have
that digest. It wraps the basis as a `corpus-instance-v1` record, `frozen-<row>`, whose generators
are the basis. The records are megabytes each (531 MiB for the seven) and are not committed:
`bases.json` and this command are.

```sh
python3 research/1963-conversion-ladder/manifest.py freeze --job laptop \
    --matrix BIN/m34_matrix --grobx BIN/grobx-driver --out FROZEN --commit "$C" \
    --workers 8,1 --wall-s 900 --write-pins        # and --job laptop-held
```

| Row | D | Elements | Terms | Record (MiB) | Basis digest | Two generations (workers, route, s) | Staircase counted | grobx grevlex digest | Read alone, peak RSS (GiB) |
|---|--:|--:|--:|--:|---|---|--:|---|--:|
| `pt-poseidon2-rf2-rp3-s0@koalabear` | 2,187 | 695 | 1,163,837 | 122.6 | `419d0fb27d671f16…` | 8, Shipping(SparseCubic), 3.14; 1, Signature, 12.83: same bytes, same digest | 2,187 | the same | 1.96 |
| `pt-poseidon2-rf2-rp3-s2@koalabear` | 2,187 | 695 | 1,163,837 | 122.6 | `ef52e262bb7b7d01…` | 8, Shipping(SparseCubic), 3.14; 1, Signature, 12.73: same bytes, same digest | 2,187 | the same | 1.96 |
| `pt-poseidon2-rf2-rp3-s3@koalabear` | 2,187 | 695 | 1,163,837 | 122.6 | `16e3252b467c1ec1…` | 8, Shipping(SparseCubic), 3.11; 1, Signature, 12.48: same bytes, same digest | 2,187 | the same | 1.96 |
| `pt-feistel-mimc-r7@w59` | 2,187 | 7 | 40 | 0.0 | `ba3947851739f416…` | 8, Signature, 0.00; 1, Signature, 0.00: same bytes, same digest | 2,187 | the same | 0.00 |
| `pt-poseidon2-rf2-rp2-s0@goldilocks` | 2,401 | 335 | 627,469 | 54.1 | `7999b57a5f53b338…` | 8, Shipping(SparseHighDegree), 0.88; 1, Shipping(SparseHighDegree), 4.12: same bytes, same digest | 2,401 | the same | 0.73 |
| `pt-poseidon2-rf2-rp2-s1@goldilocks` | 2,401 | 335 | 627,469 | 54.1 | `beda48ac5fd85477…` | 8, Shipping(SparseHighDegree), 0.90; 1, Shipping(SparseHighDegree), 4.27: same bytes, same digest | 2,401 | the same | 0.73 |
| `pt-poseidon2-rf2-rp2-s2@goldilocks` | 2,401 | 335 | 627,469 | 54.1 | `f4daef962f302fb0…` | 8, Shipping(SparseHighDegree), 0.89; 1, Shipping(SparseHighDegree), 4.13: same bytes, same digest | 2,401 | the same | 0.73 |

A rung with a pin is held to it: `freeze` fails if a later generation has another digest, and
`plan` refuses frozen files that are not the pinned input and basis. A Zeebra attempt whose
reply's `frozen_basis_sha256` is not the pin is recorded incomplete.

## What each engine takes

- **Zeebra** converts from the frozen basis: `m34_matrix --task lex --frozen-basis` (#1963, this
  branch) takes the record's generators as the reduced grevlex basis and runs no basis engine.
  The library's `convert_to_lex_with_options` already took a basis; only the driver changed.
- **grobx** takes generators and an order, and no basis: with `order: lex` it computes a grevlex
  basis and then converts, and reports the two phases apart. `--comparand-from row` (used for
  `records.jsonl.gz`) gives it the row's generators; `--comparand-from frozen` gives it the frozen
  basis as generators. Its FGLM clock is the same either way; its grevlex phase is not, see below.
- **msolve** did not run. The installed 0.11.0 has no `-x` flag (0.12.0's lex-basis output) and
  refuses a characteristic of 2³¹ or more; main expects 0.12.0. The `msolve-lex` arm is planned
  and validated, and has never been run.

### grobx given the frozen basis (the first run)

One attempt a cell, from `records-comparand-frozen.jsonl.gz` beside the medians of `records.jsonl.gz`:

| Row | Threads | Given the frozen basis: its grevlex (s) | FGLM (s) | Peak RSS (GiB) | Given the row: its grevlex (s) | FGLM (s) | Peak RSS (GiB) |
|---|--:|--:|--:|--:|--:|--:|--:|
| `pt-poseidon2-rf2-rp3-s0@koalabear` | 1 | 98.3 | 3.75 | 3.14 | 8.9 | 3.10 | 0.52 |
| `pt-poseidon2-rf2-rp3-s0@koalabear` | 8 | 47.5 | 3.24 | 3.05 | 7.7 | 3.11 | 0.55 |
| `pt-poseidon2-rf2-rp3-s2@koalabear` | 1 | 91.6 | 3.25 | 2.82 | 8.9 | 3.11 | 0.53 |
| `pt-poseidon2-rf2-rp3-s2@koalabear` | 8 | 53.2 | 3.48 | 2.74 | 7.7 | 3.14 | 0.55 |
| `pt-feistel-mimc-r7@w59` | 1 | 0.0 | 12.19 | 0.10 | 0.0 | 11.91 | 0.10 |
| `pt-feistel-mimc-r7@w59` | 8 | 0.0 | 12.45 | 0.10 | 0.0 | 11.86 | 0.10 |
| `pt-poseidon2-rf2-rp2-s0@goldilocks` | 1 | 426.3 | 82.28 | 5.02 | 46.6 | 79.12 | 0.42 |
| `pt-poseidon2-rf2-rp2-s0@goldilocks` | 8 | 143.3 | 83.75 | 4.49 | 12.7 | 79.20 | 0.46 |

The reduced basis is a far worse input to grobx's grevlex phase than the row's generators, and
that time is outside the FGLM clock in both cases. The run was stopped after 44 attempts and
replaced by one from each row's generators.

## Reproduce the laptop run

```sh
C=0ba50df0ea317f9f929267fc7fd656f718971fd4; S=<scratch outside the checkout>
mkdir -p $S/src $S/bin && git archive "$C" | tar -x -C $S/src
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
(cd $S/src && CARGO_TARGET_DIR=$S/target cargo build --release --locked --features research-sigf4 \
    --example m34_matrix --example lex_pipeline --example sig_f4_study)
(cd $S/src/tools/external/grobx-driver && CARGO_TARGET_DIR=$S/target-grobx cargo build --release --locked)
cp $S/target/release/examples/{m34_matrix,lex_pipeline,sig_f4_study} $S/target-grobx/release/grobx-driver $S/bin/
D=research/1963-conversion-ladder
for J in laptop laptop-held; do
  python3 $D/manifest.py freeze --job $J --matrix $S/bin/m34_matrix --grobx $S/bin/grobx-driver \
      --out $S/frozen --commit "$C" --workers 8,1 --wall-s 900
  python3 $D/manifest.py plan --job $J --matrix $S/bin/m34_matrix --grobx $S/bin/grobx-driver \
      --frozen $S/frozen --inputs $S/inputs --comparand-from row --commit "$C" --agent laptop > $S/$J.json
  python3 $D/manifest.py check $S/$J.json
  python3 $D/run.py $S/$J.json $S/out-$J
done
cat $S/out-laptop/attempts.jsonl $S/out-laptop-held/attempts.jsonl | gzip -n > $D/records.jsonl.gz
python3 $D/tables.py tables $D/records.jsonl.gz > $D/tables.md
```

## Binaries of this run

| Binary | SHA-256 |
|---|---|
| `m34_matrix` (`--features research-sigf4`) | `544bc96242ef7df2a16b9e6088fa78ff5d9bbb25a2b82e896f040cd8da51091e` |
| `lex_pipeline` | `8d68e6b62d90c789141937974c3bbad4687776b47a6a5a23fcb486ce675eb87b` |
| `sig_f4_study` | `179b753e47fbe6604e0a8f8f6f60fbb9605c298d8427c8a86e3f80fb2cefc8ce` |
| `grobx-driver` | `086d1124ec45869cb5acd873eb520546ff9b66b2ae0e4a3788f91ae88a266872` |

## Validated offline, and not

- **Validated:** every rung's input record generates (`build`), and `m34_matrix` instantiates
  each rung's ring for both tasks (`--route-only`). The bench forms of `short` and `short-held`
  were planned over the laptop's frozen rungs in publication mode, with and without 56 members,
  against a synthetic topology of the bench host's shape (8 CCDs of 8 cores, as
  `tools/test/bench-placement-test.py` builds it), and pass `bench-job`'s `validate`: 324, 333
  and 384 attempts. `manifest.py --self-test` repeats that on stand-in records.
- **Not validated:** `plan` for any rung above D = 2,401 (it needs the rung's frozen basis);
  `bench-job submit`, `run`, placement on the real topology, reservation and the whole-box
  window (none runs on macOS); `tables.py extract` against a real journal (its record parser is
  covered by `--self-test` and by the laptop run through `run.py`); the `msolve-lex` arm's
  output parser and its lex digest against a real `msolve -x 2`; the 56-member arm itself.
