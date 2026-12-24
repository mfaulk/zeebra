# A wide-system panel against grobx at equal counts: the declaration and its digests (#1934)

**Verdict:** pending. The panel is declared and its digests are checked on the laptop: 172 attempts over both AIR chain rows and six guard rows returned one `reduced-basis-v1` digest a row, from both engines and under every switch setting; the read is the bench host's.

**Measured at:** Zeebra `0a7cc26e26655ef426755ba57e1d301c6b4d5309` (tag
`measured/1934-wide-panel`), 2026-12-24 UTC. grobx 0.202.2 `4062aef6`, `exact_reduction`, through
`tools/external/grobx-driver` at that commit. Apple M4 Pro (10 performance and 4 efficiency
cores, 48 GB), macOS 15.7.3 arm64; Zeebra under rustc 1.95.0 and the driver under its pinned
1.99.1, both `--release` (thin LTO, 16 codegen units) from one `git archive`, Zeebra with no
feature. **Development figures, unpinned, laptop:** direct invocation, one run a cell, on a
machine another session was timing on (one-minute load 3.5–6.4). Every time and ratio below is
one of those and none is the read.
[Records, tables and reproduction](../../research/1934-wide-panel/README.md).

This is the laptop stage of #1934 (part of #1925): the panel, the script that writes its
`tools/bench-job` manifests, and a digest check of the rows that fit a laptop. The figures of
other notes quoted here are those notes' own, at their own commits.

## 1. The panel

`python3 research/1934-wide-panel/panel.py list` prints it. Each row list is read from the study
that froze it.

| Rows | What | Counts | Repetitions |
|---|---|---|--:|
| `poseidon2-air-chain-{1,2}@babybear` | the chain rows: 314 and 612 variables | 1, 8, 16, 32 | 9 (comparison), 7 (switches) |
| `poseidon2-air-chain-{3,4}@babybear` | 910 and 1,208 variables, a discovery-tier job of its own | 1, 8, 16, 32 | 3 |
| the held-out family | a wide row that is not a Poseidon2 AIR; a slot, not yet a row (§5) | 1, 8, 16, 32 | 9 |
| M40's 24 guard rows | as `research/2161-integration/job-95a5a066c982.json` holds them | 1, 8 | 3 |
| M42's panel, six rows | `PANEL` of `research/1804-z0/manifest.py` | 1 | 1 |

Every count is on whole CCDs of the bench host (CPUs 8–39, `run.placement: whole-ccd`, an attempt
on the first *w* cores with their SMT siblings idle).

**Arms.** Every Zeebra arm is one `m34_matrix`, built `--release --locked` with no feature, under
other flags.

| Arm | Command |
|---|---|
| `zeebra-default` | `--engine adaptive`, no switch flag: the default route |
| `zeebra-f4` | `--engine f4`: conventional F4 forced |
| `grobx-plain-tN` | grobx with `signatures: false`, its public plain F4, N threads |
| `grobx-default-tN` | grobx's default engine, N threads |
| `zeebra-none`, `zeebra-all` | every switch off; every switch on |
| `zeebra-only-K` | switch K on and the other five off: K read alone |
| `zeebra-without-K` | every switch on but K: what K adds to the others |
| `<arm>-stages` | the same with `--stages` |
| `guard-…`, `panel-…` | `none`, `default`, `all` on M40's rows and on M42's, with those reads' own command lines |

- **Exact against exact.** Both grobx arms set `exact_reduction`, so no row is ruled zero by a
  random draw, and reply with the digest only. grobx is pinned at the driver's `Cargo.toml`
  revision, 0.202.2, the pin M45 moved to (#2304).
- **Statistics.** A cell is the median of its complete, unflagged attempts on the engine's own
  clock (Zeebra `call_ns`, grobx `solve_ns`). A ratio is the median of per-repetition ratios with
  `tools/bench_stats.py`'s paired bootstrap, arms rotated one place a repetition
  (`tables.py`).
- **Peak RSS** is recorded for every attempt by `bench-job` (the solver's own peak, else the
  attempt cgroup's).
- **Stage clocks.** #1935's clocks cost time when on, so they are read in a `stages` job that
  repeats every Zeebra cell with `--stages`; a staged attempt is not a timing record.
- **Together, in two forms.** Several switches target the same time, so each is read alone
  (`none` ÷ `only-K`) and for what it adds to the rest (`without-K` ÷ `all`), and all six at once
  (`none` ÷ `all`).

**Rules**, from the issue, as `panel.py` holds them:

- A switch is on by default if the chain rows gain at least 1.10× from it, every digest is
  unchanged, and no guard is slower than 1.02× or over 1.10× in peak.
- The workstream goal is met if both chain rows and the held-out family are at most 2× of
  grobx's plain F4 at one worker and at 8.
- A switch that gains on the chain and loses on the held-out family stays off, and the note of
  the read says which property separated them.

## 2. The switches that exist

| Key | Option | From | Default at `recommended` | On | Off |
|---|---|---|---|---|---|
| `mask` | `F4Reduction::reducer_support_mask` | #1937 | on | the default | `--no-reducer-support-mask` |
| `leads` | `F4Pairs::sparse_leads` | #1939 | on (#2244) | `--sparse-pair-leads` | `--no-sparse-pair-leads` |
| `ordered` | `F4Reduction::ordered_row_insert` | #2177 | on (#2244) | `--ordered-row-insert` | `--no-ordered-row-insert` |
| `indexed` | `F4Reduction::indexed_term_sort` | #1941 | on (#2244) | `--indexed-term-sort` | `--no-indexed-term-sort` |
| `symbolic` | `F4Reduction::sparse_symbolic` | #1939 | on (#2244) | `--sparse-symbolic` | `--no-sparse-symbolic` |
| `support` | `F4Reduction::support_term_sort` | #2262 | off | `--support-term-sort` | the default |

Every switch is reachable in both states from one binary: the two with a single flag have it for
the state that is not the default. `panel.py --self-test` checks each flag against
`examples/m34_matrix.rs`.

Five of the six are already on by default: four since #2244's pinned guard read
([`2242-2244-default-flips.md`](2242-2244-default-flips.md)) and the mask since #1937
([`1937-reducer-support-mask.md`](1937-reducer-support-mask.md)). M45 S proposes the sixth
([`m45-s-conventional.md`](m45-s-conventional.md)). What this panel adds for them is the read
beside grobx at equal counts, the leave-one-out form, and the held-out family.

## 3. The digest check

172 attempts, all complete; nothing was killed at the 1,800 s wall or the 24 GiB bound. Each row
has one digest over every arm, count and engine, and it is the digest a bench-host publication
job recorded for the row ([`tables.md`](../../research/1934-wide-panel/tables.md) §1).

| Row | Attempts | Arms | Digests | Equal to the earlier record |
|---|--:|---|--:|---|
| `poseidon2-air-chain-1@babybear` | 68 | default, forced F4, 14 switch arms, grobx plain and default, at 1 and 4 workers; the 16 Zeebra arms again with `--stages` | 1, `4e12d9b7aafd…` | yes (#2274) |
| `poseidon2-air-chain-2@babybear` | 68 | the same | 1, `fb8d35abb195…` | yes (#2274) |
| `eco-12@babybear`, `mq-full-11-s0@babybear`, `noon-9@babybear` | 6 each | every switch off, the default, every switch on, at 1 and 4 workers | 1 each | yes |
| `katsura-12@w59`, `gen-chandrasekhar-h-11@w59`, `noon-9@w59` | 6 each | the same | 1 each | yes |

- The chain rows take `Shipping(SparseCubic)` under the default route on every attempt, which is
  conventional F4 with the caller's options, so the switch flags reach the default route.
- Heights 3 and 4 were not attempted, nor the other 18 guard rows, nor M42's panel.
- The six guard rows have 9 to 12 variables and take the dispatcher's `Signature` route on
  every attempt. Four of the six switches act only above 32 variables, and all six are options
  of conventional F4. With every switch on the guards' call was 0.99–1.01× of every switch off,
  one run a cell.

## 4. Where the chain stands, as development figures

One run a cell, on a shared laptop; [`tables.md`](../../research/1934-wide-panel/tables.md)
§2–§6 has every cell.

| Row | Workers | Default route (s) | grobx plain F4 (s) | Ratio | Every switch off (s) |
|---|--:|--:|--:|--:|--:|
| `poseidon2-air-chain-1@babybear` | 1 | 0.593 | 0.041 | 14.5× | 1.811 |
| `poseidon2-air-chain-1@babybear` | 4 | 0.589 | 0.040 | 14.6× | 1.635 |
| `poseidon2-air-chain-2@babybear` | 1 | 2.511 | 0.126 | 19.9× | 12.568 |
| `poseidon2-air-chain-2@babybear` | 4 | 2.632 | 0.121 | 21.7× | 10.036 |

- The 83× and 173× of [`1909-air-chain-attribution.md`](1909-air-chain-attribution.md) are now
  about 15× and 20× on the same machine class. The goal of 2× is not near on either row, with
  every switch on (12.8× and 17.9× at one worker).
- With the other five on, `mask` and `indexed` each read 0.99–1.05×: `sparse_symbolic` searches
  reducers on support lists and `support_term_sort` takes the setup sort's place. `leads`,
  `ordered` and `symbolic` each read 1.2–2.3× there, and `support` 1.12–1.16×. One run a cell;
  the bench host decides.
- **A third of the default call is in no named clock.** With `--stages`, `other_ns` is 0.199 s
  of a 0.590 s call on chain 1 and 0.914 s of 2.493 s on chain 2. Over the 32 staged attempts
  a row, it is 0.012–0.015 s and 0.051–0.066 s on every arm with `ordered_row_insert` off, and
  0.18–0.21 s and 0.90–1.02 s on every arm with it on. That matches the option's documented
  construction of the returned polynomials at the end of the call; it was not profiled here.
  #1935's bound of 5% unattributed does not hold on the default route.

## 5. The held-out family

The issue asks for a second wide family that is not a Poseidon2 AIR, from the importers, held out
until the builds are frozen. No engine was run on any candidate here, and no basis or timing of
one was read: the list below is the variable count, generator count and field of each fixture,
from the first three columns of #1977's census table (`research/1977-structure/table.md`) and the
importers' tests.

| Fixture | Importer | Variables | Generators | Field | Under the rule |
|---|---|--:|--:|---|---|
| `halo2/poseidon` (`Pow5Chip`, `P128Pow5T3`) | `halo2.rs` | 141 | 139 | Pallas Fq, 255 bits | no grobx arm: the driver takes a u64 modulus |
| `acir/logic` | `acir.rs` | 39 | 40 | BN254 Fr, 254 bits | under 100 variables |
| `acir/sum` | `acir.rs` | 28 | 29 | BN254 Fr | under 100 variables |
| `halo2/lookups` | `halo2.rs` | 23 | 54 | Pallas Fq | under 100 variables |
| `acir/memory_write` | `acir.rs` | 17 | 15 | BN254 Fr | under 100 variables |
| `air/fibonacci` | `air.rs` | 11 | 9 | BabyBear | under 100 variables |

The other fourteen fixtures have at most 9 variables. `src/ccs.rs` has no fixture of its own.

**The rule** (`panel.py`, `held_out_problem`), on declared facts only: the row is not a Poseidon2
AIR; it has at least 100 variables; its field is a prime that grobx's driver accepts, since the
goal is a ratio to grobx. Among rows that pass, the one with the most variables, then the most
generators, then the first name. `panel.py plan held-out --held-out ID` refuses a row that fails
it.

**Finding: no committed importer fixture passes.** Only `halo2/poseidon` is wide, at 141
variables, and it is over a 255-bit field, where grobx cannot run and the 2× goal cannot be read.
The slot is declared and empty. Filling it is the owner's choice, or the bench stage's on the
owner's word, among:

1. a deployed circuit exported through an importer at a field of 64 bits or fewer, which is
   #1368's remaining item;
2. `halo2/poseidon` as a Zeebra-only row, which reads the switches and the digests on a second
   family but not the goal;
3. the same gadget re-exported over a small prime, if the exporter allows it.

Whichever it is, the row is fixed and looked at only after the binaries are in the pinned store.

## 6. Gaps

- **#1936 and #2201 have no switch.** The one-lcm pair update and its gate are unconditional, so
  they cannot be read on ÷ off from one binary. Their read is against an older binary
  ([`2201-pair-update-gate.md`](2201-pair-update-gate.md)). #1936 is still open.
- **#1916 has nothing merged under its number.** [`2148-air-gap.md`](2148-air-gap.md) folded what
  was left of it into #1939 and #1941.
- **The reply does not echo the six switches.** `m34_matrix` prints `coprime_stop`,
  `promote_first` and their like, but not these, so the arm's name is the only record of the
  setting.
- **Height 3 is not 1,208 variables.** The issue writes "height 3 (1,208 variables)";
  `poseidon2-air-chain-3@babybear` has 910 and `-4` has 1,208 (16 + 298 a row). The `tall` job
  reads both.
- **The held-out slot is empty** (§5).
- **Guards for each switch alone are conditional.** The `guards` job reads `none`, `default` and
  `all`; `--switch K` adds `guard-without-K`, 450 s each, for a switch that passed the chain bar.

## What remains

The read, on the bench host, at the commit it is run from (`C`):

```sh
C=$(git rev-parse HEAD); B=/buildcache/cargo-target/zeebra-1934; R=$PWD; P=research/1934-wide-panel
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
mkdir -p $B/src; git archive "$C" | tar -x -C $B/src
tools/bench-job quiet-needed                    # exit 1 = no job a build would hold
(cd $B/src && CARGO_TARGET_DIR=$B/zeebra $R/tools/bench-job build-lock -- \
    cargo build --release --locked -j24 --example m34_matrix)
(cd $B/src/tools/external/grobx-driver && CARGO_TARGET_DIR=$B/grobx RUSTFLAGS='-C target-cpu=x86-64-v3' \
    $R/tools/bench-job build-lock -- cargo build --release --locked -j24)
M=$(python3 tools/pinned_store.py put $B/zeebra/release/examples/m34_matrix --note "#1934 m34_matrix at $C")
G=$(python3 tools/pinned_store.py put $B/grobx/release/grobx-driver --note "#1934 grobx-driver at $C")
# The builds are frozen here. Only now is the held-out row chosen (§5) and its record written.

common="--matrix $M --grobx $G --commit $C --agent $(scripts/agent/zb-claim.sh id) --inputs $B/inputs --store"
tools/bench-reserve.sh reserve 1,2,3,4
for job in chain switches stages guards panel-w1 tall; do
    python3 $P/panel.py plan $job $common > $B/$job.json && python3 $P/panel.py check $B/$job.json
    tools/bench-job submit $B/$job.json         # prints the job id
    tools/bench-job run <job-id> > /buildcache/bench-jobs/<job-id>.log 2>&1
done
tools/bench-reserve.sh release
python3 $P/tables.py extract /buildcache/bench-jobs/<job-id>... --out $P/records-bench.jsonl.gz
python3 $P/tables.py tables $P/records-bench.jsonl.gz > $P/tables-bench.md
```

- `--store` takes each row's record from the pinned store under the SHA-256 an earlier job
  recorded (#2274 for the AIR rows and M40's, M43 I for M42's). A row the store no longer holds
  is rebuilt with `panel.py records` and given with `--records`.
- The held-out job, once the row is chosen: `panel.py records` or the importer's export writes
  `<id>.json`, then `panel.py plan held-out $common --records DIR --held-out <id>` in place of
  `--store`.
- A switch that gains 1.10× on the chain gets its guard arm: `panel.py plan guards … --switch K`.
- M45's driver build `eba286ec…` is the same pin; using it in place of a new build keeps one
  comparand binary across the two reads.

**Hours.** 7.1 h of child wall is declared for the six jobs, 1.15 times the expected 6.2 h, with
the held-out job not estimated:

| Job | Attempts | Allowance | Basis |
|---|--:|--:|---|
| `chain` | 288 | 0.42 h | 3.3 s and 12 s of process wall an attempt at heights 1 and 2, most of it reading the record (#2274's probes); 3 s a grobx attempt |
| `switches` | 784 | 1.92 h | the same, 14 arms |
| `stages` | 384 | 0.94 h | the same, 16 arms |
| `guards` | 432 | 1.13 h | 392 s an arm a repetition over M40's rows at 1 and 8 workers (M44 I) |
| `panel-w1` | 18 | 1.42 h | 1,476 s an arm over M42's panel at one worker (M43 A) |
| `tall` | 144 | 1.29 h | 24 s and 50 s an attempt at heights 3 and 4 (#2274's probes); 10 s a grobx attempt |

The issue expected a few hours. The guards and M42's panel are 2.5 h of the 7.1 and do not shrink
with the rows; `switches` halves if it reads 1 and 8 workers only (`--workers 1,8`), which are
the goal's counts.

Not verified here: the build lines, `pinned_store.py put`, `--store`, `submit`, `run` and
`reserve` (none runs on macOS), `run.placement` (its check reads `/sys`), and `extract` against a
real journal (its parser is covered by `tables.py --self-test` only). `plan` and `check` were run
on the laptop in publication mode with the laptop's binaries for `chain`, `switches`, `stages`
and a six-row `guards`: 288, 784, 384 and 144 attempts, valid apart from the placement.

Before or with the read:

- Choose the held-out row, or record that the goal is read on the chain alone (§5).
- Decide whether `other_ns` on the default route needs a clock before the read (§4): a third of
  the call is the largest unnamed term this panel will report.
