# The scored small-prime panel against msolve and Singular: declaration (#1351)

**Verdict:** reference — declared panel, scoring protocol and plumbing smoke

**Measured at:** not measured here — this note declares a panel before any read, and contains no
time and no memory figure. The counts of §3 are deterministic and were taken at `dc69c393` on a
macOS arm64 laptop; the plumbing smoke of §7 ran there too and kept no time.
**Amended before any read** by #1588: a fifth, fresh 16-bit prime, GF(40009), is a second untouched
field (§2). Nothing at 40009 was read before the amendment was committed.
**Issue:** #1351, laptop stage. Part of #1358 (small-prime competitiveness); M38 nice-to-have
(#1565). **Scripts:** [`research/1351-small-prime-panel/`](../../research/1351-small-prime-panel/README.md).

#1358 says nothing in it can be accepted or rejected without a panel. This is that panel: rows,
split, tasks, arms and scores fixed before any read, so the bench host's baseline cannot choose
them. Package G's GF(65521) column (#1566, [`m38-g-reads.md`](m38-g-reads.md)) is a first reading
of this regime. Its four rows are declared development rows here, with G's input digests.

## 1. What is declared

| | |
|---|---|
| Fields | GF(32003), GF(40009), GF(65521), GF(2³⁰ + 3) = GF(1073741827), GF(2³¹ − 1) |
| Families | Chandrasekhar-H 11–12, Katsura 11–12, Eco 12–13, Cyclic 7–8, dense MQ 11–12 (`mq-full-N-s0`), Noon 8–9 |
| Rows | 12 per field, 60 in all: 36 development, 24 untouched (every row at 40009 and at 2³⁰ + 3) |
| Tasks | T1 reduced grevlex basis; T2 univariate eliminant in the last variable; T3 every point over GF(p) |
| Arms | Zeebra default (`f4`) and best opt-in (`--engine adaptive`) at 1 and 16 workers, Zeebra probabilistic at 1 and 16; msolve 0.11.0 exact (`-l 2`) and probabilistic (`-l 42`, `-l 44`) at 1 and 16; Singular, one thread |
| Scores | 12 declared cells (§6): geometric mean of Zeebra / comparand per split and width, with every other outcome counted |
| Attempts | T1 2,340, T2 1,947, T3 759: 5,046 at 3 repetitions and a 300 s cap (3,984 before #1588) |

## 2. Fields and the split

The split follows the lineage contract's **S5-field** protocol
([`corpus-lineage.md`](corpus-lineage.md)): field twins may cross the split, complete field
definitions may not, and every untouched formulation needs a development twin. The rule, fixed
before any read:

- **Every row at 2³⁰ + 3 is untouched** (evaluation). That prime has no frozen digest and no
  published row ([`cross-library-corpus.md`](cross-library-corpus.md) §4); it sits below msolve's
  sparse-FGLM bound, so every comparand offers T1 and T2 there.
- **Every row at 40009 is untouched** (evaluation; #1588). It is the 16-bit untouched support, at
  or below the small lane's bound of 46,337 as GF(32003) is, and below Singular's `factorize`
  bound, so every comparand offers there every task it offers at GF(32003).
- **Every row at GF(32003), GF(65521) and 2³¹ − 1 is development.** #1352 counted its rows at
  GF(32003) and 2³¹ − 1 and asked that this panel treat them as exposed; M33 used GF(32003); M36 and
  M37 tuned at 2³¹ − 1; #1566 reads four rows at GF(65521).

`panel.py lineage` checks the split with `corpus_lineage.check_split` over the catalog's records,
projected to the strict `corpus-instance-v1` shape: 60 records, 24 evaluation, no leakage. The 24
untouched inputs' normalized digests appear in no other file in the repository, and in no other
panel's `catalog-digests.json`; no other panel holds a row at either untouched field (tests hold
the last two).

**The 16-bit untouched support (#1588).** As first declared, the panel had none: both 16-bit
primes are exposed, S5-field cannot split a field, and a fresh-seed dense MQ cohort does not help,
because `mq-full-N-sK` shares its support with `mq-full-N-s0` and the contract keeps fixed-support
coefficient resamples together. The owner chose a fifth, fresh 16-bit prime as a second evaluation
field, which S5-field allows. The rule for it: no frozen digest, published row or field use anywhere
in the repository, and p ≤ 46,337, so that its rows exercise the small lane GF(32003)'s do.
**40009**, the first prime above 40,000, meets it. The search, at `61cd9c16`:

- `git grep -P '(?<![0-9a-fA-F])40009(?![0-9a-fA-F])'` finds one line: the trial-division table in
  `src/integers/prime_factors/small_primes.rs`. Every other occurrence of the digits is inside a
  hash or a longer number.
- `git grep -i` for `gf40009`, `zp40009`, `40,009`, `40_009`, `40 009` and `0x9c49` finds nothing.
- The 12 new normalized input digests occur in no tracked file at that commit.

The rows at 40009 are the twelve every field has, by the same rule from the same counts (§3); no
count was taken at 40009. The cost is a quarter more bench time: 1,062 more attempts, 5,046 in all
(§1).

## 3. The rows, chosen from counts

The rule, from counts only: **two consecutive rungs per family. The upper rung is the one G reads
at GF(65521) where G reads the family; otherwise it is the largest rung whose quotient dimension D
at GF(32003) is at most 2,048, Katsura-12's.** Cyclic is the one exception, stated in its row.

D is `zeebra --task dimension` at GF(32003), a development field. The other columns come from the
input. `research/1351-small-prime-panel/counts.json` holds them all.

| Row | Variables | Degrees | Bézout bound | Terms | D | Why this rung |
|---|--:|---|--:|--:|--:|---|
| Chandrasekhar-H 11 | 11 | 2 | 2,048 | 143 | 2,048 | below G's rung |
| Chandrasekhar-H 12 | 12 | 2 | 4,096 | 168 | 4,096 | G's rung |
| Katsura-11 | 11 | 1, 2 | 1,024 | 107 | 1,024 | below G's rung |
| Katsura-12 | 12 | 1, 2 | 2,048 | 126 | 2,048 | G's rung |
| Eco-12 | 12 | 1–3 | 118,098 | 89 | 1,024 | below |
| Eco-13 | 13 | 1–3 | 354,294 | 103 | 2,048 | largest with D ≤ 2,048 (Eco-14: 4,096) |
| Cyclic-7 | 7 | 1–7 | 5,040 | 44 | 924 | Cyclic-8 has no finite D, so this is the upper zero-dimensional rung |
| Cyclic-8 | 8 | 1–8 | 40,320 | 58 | positive-dimensional (Krull dimension 1) | #1352's unexplained work gap; T1 only |
| dense MQ 11 (`mq-full-11-s0`) | 11 | 2 | 2,048 | 858 | 2,048 | below G's rung, as M36 and M37 |
| dense MQ 12 (`mq-full-12-s0`) | 12 | 2 | 4,096 | 1,092 | 4,096 | G's rung |
| Noon-8 | 8 | 3 | 6,561 | 72 | 6,545 | below G's rung |
| Noon-9 | 9 | 3 | 19,683 | 90 | 19,665 | G's rung |

Degrees list the distinct generator degrees. D is the number of solutions over the algebraic
closure, with multiplicity, and is the size of the FGLM problem T2 and T3 solve. Generic
zero-dimensionality and D are expected to carry to the other primes; the baseline checks this,
because every engine's answer must agree on each row (§6). The number of points **over GF(p)**
depends on p and is an output of T3, not a selection count.

The catalog is M36's builder, `research/1333-m36-panel/catalog.py --panel-dir`, and is rebuilt,
not committed. `catalog-digests.json` holds every record's normalized input digest and the
catalog's SHA-256. The four G rows have G's digests, and the eight rows M37 also holds at
2³¹ − 1 have M37's. `examples/m33_qualify` gained `--field gf1073741827`, and dense MQ at
GF(32003), as input generators only (#1462's build-time concern: no engine is instantiated); #1588
added `--field gf40009` the same way.

## 4. The three tasks, and what each engine is charged with

Each task is its own score, and a cheaper task is never put in a dearer one's column
([`external-comparison-protocol.md`](external-comparison-protocol.md) §1).

| Task | Zeebra (`zeebra` CLI) | msolve 0.11.0 | Singular | Answer digest |
|---|---|---|---|---|
| **T1** reduced grevlex basis | `--task gb`; charged: the basis | `-g 2`; charged: F4 | `std` under `dp` with `redSB`, `redTail`; charged: `std` | `reduced-basis-v1` (`m34_public_corpus.basis_digest`) |
| **T2** eliminant in the last variable | `--task eliminant`; charged: basis + conversion | default mode with `-c 0`; charged: F4 + sparse-FGLM + the rational parametrization, whose first polynomial is the eliminant. msolve has no cheaper route to it | `std` under `dp`, `fglm` into `lp`; the lex basis's univariate element; charged: both | `eliminant-v1`: monic coefficients, constant first |
| **T3** every point over GF(p) | `--task solutions`; charged: basis, conversion, roots | not offered (its prime-field answer is a parametrization; root finding in a driver would time the driver) | `std`, `fglm`, then from the last variable up: `factorize` the univariate element, substitute each root, `std`; charged: all of it | `points-v1`: the sorted point set |

T2 is the eliminant, not the lex basis, because it is the one T2 object all three engines offer:
msolve has no lex order (`msolve.rs`). `-c 0` stops msolve from answering another question: at its
default `-c 2` it may permute the variables or add a linear form, and the parametrization is then of
another ideal or in another variable. A run whose output names other variables or another
separating form is no answer (`panel.py`, `msolve_eliminant`).

**Honest rows** (no time, never in a ratio):

| Arm | Task | Rows | Why |
|---|---|---|---|
| every arm | T2, T3 | Cyclic-8 | positive-dimensional: no finite quotient |
| msolve, all three | T2 | every row at 2³¹ − 1 | sparse-FGLM refuses p ≥ 1,515,531,529 (`MAX_CHARACTERISTIC_ELIMINANT`) |
| msolve, all three | T2 | rows whose last variable does not separate the points | `-c 0`: msolve exits 1 rather than change the problem. Cyclic and Noon did so in the smoke (§7) |
| msolve, all three | T3 | every row | no point list over GF(p) |
| `zeebra-prob` | T3 | every row | `--probabilistic` has no route to every point (`docs/guide/cli.md`) |
| Singular | T3 | every row at 2³⁰ + 3 and 2³¹ − 1 | `factorize` refuses characteristic > 2²⁹ |

The manifests do not run an arm on a row it refuses (`panel.py`, `refusal`), except msolve's
non-generic rows, which no count predicts: msolve runs them and its exit is the honest row.

## 5. The arms

| Arm | Command | Guarantee | Workers |
|---|---|---|---|
| `zeebra-f4` | `zeebra -f in.ms <task> -t W --time-limit 300 -v` | exact | 1, 16 |
| `zeebra-adaptive` | the same with `--engine adaptive` (the dispatcher); the best opt-in, declared now | exact | 1, 16 |
| `zeebra-prob` | the same with `--probabilistic` (Monte Carlo F4, bound 2⁻³²) | probabilistic, bound stated | 1, 16 |
| `msolve-exact` | `msolve -f in.ms -t W <task> -l 2 -v 2` | exact | 1, 16 |
| `msolve-prob-42`, `msolve-prob-44` | the same with `-l 42` and `-l 44` | probabilistic, no bound stated | 1, 16 |
| `singular` | `Singular -q --no-rc --no-warn t<N>.sing` | exact | 1 |

msolve writes its answer to standard output, with no `-o` (§7). Every Zeebra arm is
`--release` (thin LTO, 16 codegen units), as #1459 requires of both sides of a ratio; msolve and
Singular are the bench host's provisioned builds. Every input file is generated by `panel.py
inputs`, and their SHA-256s are in `input-digests.json`.

The `zeebra` binary serves GF(40009) and GF(65521) through its runtime prime field at every row;
GF(32003) and 2³⁰ + 3 are compiled in at 11 variables and below and served at runtime above
(`zeebra --help`). The runtime field builds the same small lane by value (`runtime_prime.rs`), so
40009's rows reach the lane GF(32003)'s do. A gap between 40009 and GF(32003) on rows of 11
variables or fewer may be that difference and not the prime; GF(65521), runtime throughout, is
the development control for it.

## 6. Scores and gates

**Statistics.** The score statistic is each arm's **process wall**: what a caller pays, and the
same file-in, text-out work for every engine. Each arm's **engine clock** is the second named
statistic, never a substitute (protocol §7.2): `zeebra -v`'s `total` (its `solve` stage for T3),
msolve's F4 `overall(elapsed)` for T1 and `msolve overall time` for T2, and the Singular script's
`rtimer` around the computation.

**Gates, before any ratio:**

1. **Answers agree.** On each (row, task), every usable answer has the same digest. A row where two
   differ takes no ratio on that task, for any arm, and is counted as `answers disagree`.
2. **Like for like.** Same row, task, cap, memory ceiling and worker count. Exact is never scored
   against probabilistic: an exact Zeebra arm meets `msolve-exact` and Singular, and `zeebra-prob`
   meets msolve's probabilistic arms. Singular is serial, so it is scored at one worker only.
3. **Timing evidence.** A stop, an honest row or a failure is never a time. It is counted
   (`Zeebra only`, `comparand only`, `neither`) and never enters a ratio.
4. **Floor.** Both operands at least 0.1 s of process wall (twice Singular's measured startup floor
   of about 36 ms, the largest of the three), and 50 ms of engine clock (five times msolve's
   10 ms print granularity). A pair below is `below floor`.
5. **Clean attempts.** bench-job's contamination verdict holds, publication mode, arms rotated.

**The scores** are 12 cells, each at every listed worker count, per split and per width (16-bit:
GF(32003) and GF(65521) development, GF(40009) untouched; 31-bit: 2³¹ − 1 development, 2³⁰ + 3
untouched). Each cell is the **geometric mean of Zeebra /
comparand** over the rows that pass every gate, with the row count, the wins, and every other
outcome's count:

| Task | Class | Zeebra arms | Comparand | Workers |
|---|---|---|---|---|
| T1 | exact | `zeebra-f4`, `zeebra-adaptive` | msolve (`-l 2`) | 1, 16 |
| T1 | exact | `zeebra-f4`, `zeebra-adaptive` | Singular | 1 |
| T1 | probabilistic | `zeebra-prob` | msolve, the faster of `-l 42` and `-l 44` on each row | 1, 16 |
| T2 | exact | `zeebra-f4`, `zeebra-adaptive` | msolve (`-l 2`) | 1, 16 |
| T2 | exact | `zeebra-f4`, `zeebra-adaptive` | Singular | 1 |
| T2 | probabilistic | `zeebra-prob` | msolve, the faster probabilistic arm | 1, 16 |
| T3 | exact | `zeebra-f4`, `zeebra-adaptive` | Singular | 1 |

The probabilistic cell pairs a stated bound (Zeebra's 2⁻³²) with msolve's unstated one. That is
the class M36's scoreboard keeps in separate columns; the score names both.

**Reading rule.** For each (task, class, Zeebra arm, comparand, workers): **ahead** when every
split's and width's geometric mean is below 1, untouched included; **behind** when every one is
above 1; **mixed** otherwise. A cell with no untouched ratio is **development only** and supports
no claim. **Per width** (#1588), the same rule over one width's rows alone: a claim about the 16-bit
regime reads GF(32003), GF(65521) and the untouched GF(40009); a claim about 31 bits reads 2³¹ − 1
and the untouched 2³⁰ + 3. `panel.py scores` prints both readings. T3's only comparand stops at
2²⁹, so T3 is read at 16 bits only.

## 7. Laptop smoke (plumbing, not a result)

`panel.py smoke` ran every arm on five tiny rows that are **not** in the panel (Katsura-5, Cyclic-5,
Eco-6, Noon-4, `mq-full-6-s0`) at all four fields, at one worker, from the manifests' own argv:
Zeebra at `dc69c393`, msolve 0.11.0 (Homebrew) and Singular 4.4.1. No time was kept.

- **T1:** all 7 arms agree on 17 of the 20 row-fields. On the other three, `msolve -l 42` alone
  differs, deterministically: Katsura-5, Eco-6 and `mq-full-6-s0` at **2³¹ − 1**, where it returns
  another basis (its leading terms differ). `-l 2` and `-l 44` agree with Zeebra and Singular there,
  and so does `-l 1` on Katsura-5, the one row it was tried on. Gate 1 removes such a row from every T1 ratio; the bench host's msolve build must be
  read for the same behaviour before its probabilistic cells mean anything at 2³¹ − 1.
- **T2:** every arm that answers agrees on all 20. msolve answers Katsura-5, Eco-6 and dense MQ at
  the three fields below its bound, and exits 1 at `-c 0` on Cyclic-5 and Noon-4: their last
  variable does not separate the points.
- **T3:** Zeebra's two exact arms and Singular agree on all 10 row-fields at the 16-bit primes;
  above 2²⁹ Zeebra's arms agree with each other.
- **msolve 0.11.0 segfaults in its parametrization mode when `-o /dev/stdout` names a regular file**,
  which is what bench-job's capture is (exit 139 on Katsura-5 at GF(32003); a pipe survives). With
  no `-o` it writes to standard output and completes. #1566's `-g 2` arms are unaffected.

**At 40009 (#1588),** after the amendment was committed, `panel.py smoke` ran again at all five
fields on the same five non-panel rows: Zeebra at `3f2abd29`, the same msolve and Singular. At
40009 every task agrees across every arm that answers, on all five rows: T1 all 7 arms; T2 all 7
on Katsura-5, Eco-6 and `mq-full-6-s0`, with msolve exiting 1 at `-c 0` on Cyclic-5 and Noon-4 as at
the other fields; T3 Zeebra's two exact arms and Singular, whose `factorize` serves 40009. At the
other four fields the smoke repeats the first one's outcome, `-l 42`'s three rows at 2³¹ − 1
included. No time was kept.

**`-l 42` at 2³¹ − 1 (#1593),** amended before any read: the three disagreements are msolve's, and
need a C library whose `rand()` is the Park–Miller generator, as macOS's is
([`msolve-l42-mersenne31.md`](msolve-l42-mersenne31.md)). `panel.py` probes for it, and on such a
host `msolve-prob-42` at 2³¹ − 1 is a declared refusal, an honest row with no time. The smoke then
exits 0 on the laptop, 75 of 75. On a host whose probe is false nothing changes: the manifests,
their attempt counts and gate 1 are as declared.

All three manifests pass bench-job's own `validate`, publication rules included, on the laptop's
binaries. After #1588's amendment they were regenerated and pass it again: 60 instances each, and
2,340, 1,947 and 759 attempts. T3's Singular arm runs 33 rows, 11 of them at 40009.

## 8. The bench-host session

```sh
C=<the commit this lands at on main>
B=/buildcache/cargo-target/zeebra-1351; S=$B/src-${C:0:8}; mkdir -p "$S" "$B/tmp"
git archive -o "$S.tar" "$C"; tar -xf "$S.tar" -C "$S"
export RUSTC_WRAPPER="" TMPDIR="$B/tmp"
(cd "$S" && CARGO_TARGET_DIR=$B/target cargo build --release --features external-runners \
   --bin zeebra --example m33_qualify -j24)
R=$B/target/release; IN=$B/inputs; D=research/1351-small-prime-panel; P=$D/panel.py
MS=~/.local/opt/zeebra-ext/bin/msolve; SG=$(command -v Singular); AGENT=$(scripts/agent/zb-claim.sh id)

python3 research/1333-m36-panel/catalog.py --panel-dir $D build --qualify $R/examples/m33_qualify --out $B/catalog.json
git diff --exit-code $D/catalog-digests.json           # the declared rows
python3 $P lineage --catalog $B/catalog.json            # S5-field, no leakage
python3 $P inputs --catalog $B/catalog.json --out $IN
git diff --exit-code $D/input-digests.json              # the declared inputs
python3 $P smoke --qualify $R/examples/m33_qualify --cli $R/zeebra --msolve $MS --singular $SG --out $B/smoke
Singular --version; $MS -V                              # record both in the results section
for t in T1 T2 T3; do
  python3 $P manifest $t --inputs $IN --cli $R/zeebra --cli-commit $C --msolve $MS --singular $SG \
      --agent $AGENT > $B/$t.json
  tools/bench-job submit --unattended $B/$t.json
done
tools/bench-job drain --once                            # or the systemd drain unit
# per job, once done:
python3 $P extract /buildcache/bench-jobs/<id> --inputs $IN --out $D/<t1|t2|t3>.jsonl.gz
python3 $P scores $D/t1.jsonl.gz $D/t2.jsonl.gz $D/t3.jsonl.gz
```

After #1588 the commands are the same and read five fields: the catalog holds 60 records, `lineage`
reports 24 evaluation, and `smoke` runs at 40009 too. The 40009 rows are in the same three jobs,
rotated with every other row, so the session takes about a quarter longer and needs no fourth job.

`smoke` exits nonzero on any disagreement. On the bench host its only expected one is §7's
`-l 42` at 2³¹ − 1, if that build shares it; anything else stops the session. Tag the measured
commit `measured/1351-small-prime-panel` and put the scores, with their job ids and that commit,
in a results note. This declaration is not edited after the read.

## 9. Open after this stage

- **The baseline read and every ratio:** the bench host, §8.
- **T3 has no comparand above 2²⁹.** A root finder written in Singular's language would time that
  script, not Singular, and msolve has no point output. The 31-bit T3 rows are reported, not scored.
