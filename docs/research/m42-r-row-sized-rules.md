# M42 R: dispatcher rules sized to the row (#1805)

**Verdict:** adopted: three rules are on by default after the pinned read
([M42 R adoption](m42-r-adoption.md)); the fourth, a team sized by the work done, is rejected.
`SignatureTuning::team_by_work` was removed in M45 (#2277, [`m45-a-baseline.md`](m45-a-baseline.md)
§3); `507cd063` is a commit on `main` that still carries it.
**Status:** development reads done, 2026-12-10; nothing is a default. The count puts the
dispatcher beside each forced route on 17 of M40's guard rows, two of M41's seven panel rows
and 14 smaller rungs. It finds three misroutes and no row where a different team would have
won by more than a third. The Poseidon2 round models are started on a signature attempt that
loses every measured rung by 2.7–25× (#1769). MinRank d = 3, q = 6 is sent to conventional F4
as *small* because it has five variables, and runs 4.9–6.2× slower there. And with only a
ceiling stated, the one-eighth live share stops dense MQ-15 on a rung the ceiling admits
(#1759). Each has a rule behind an off-by-default switch: `sparse_high_degree`,
`narrow_by_terms` and `resident_live_share`. With the three on, the dispatcher is on the
route of the fastest forced arm in every cell read: Poseidon2 R_P = 3 at 32 workers goes from
596 s to 138 s against 135 s for forced F4, and MinRank q = 6 from 0.49–2.25 s to 0.09–0.46 s.
The cells still over 1.10× are two reads of one route in different sessions (§4), so the
regret rule itself is for the pinned read. Dense MQ-15 completes under a 64 GiB ceiling alone
at all four fields read. The fourth switch, `team_by_work`, ran the guard rows a geometric
mean of 1.08× slower at 32 workers than the variable-count cap it would replace, after its one
corrective iteration, and is not proposed (§4). #1784's team cap is
left as merged.
**Measured at:** the count is Zeebra `1e904d50` (`origin/main` `654fca59` plus the count
scripts); the first team experiment is `4af52e3d`, the switches are `eb17d871`, and
`narrow_by_terms` on its own switch is `9d2dadd9` (tags `measured/1805-count`, `-first-team`,
`-rules`, `-on`; the branch was rebased afterwards). Each binary
is `examples/m34_matrix` built from a `git archive` of its commit in an empty target directory
with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --features
research-sigf4 --example m34_matrix`, rustc 1.99.1. Bench host: Threadripper PRO 5995WX, 64
cores in 8 CCDs, 502 GB, Linux 7.3.3.
**Every figure is a development read**, not a publication figure: one process per attempt held
to whole CCDs by `taskset`, without a reservation and not through `tools/bench-job`, beside
other sessions' builds (load average 18–38). A cell under 20 s is the median of three attempts
and a longer one is a single attempt. Records and scripts: `research/1805-row-sized-rules/`.

## 1. What was read

| Arm | Command | Reads |
|---|---|---|
| dispatcher | `--engine adaptive` | the default call, its route and its team |
| forced signature | `--engine sig` | the signature engine, on the count as its team |
| forced F4 | `--engine f4` | conventional F4 |
| switches on | `--engine adaptive` and the switch flags | the dispatcher under the rules of §3 |

Counts are 1, 8, 16 and 32 workers. *Regret* is the dispatcher's call over the fastest forced
call at that count or fewer; the plan's rule is 1.10× (`MILESTONE-SOLVING-AT-SCALE.md` §6). A
cell whose fastest forced call is under 0.05 s is a timer reading and is not counted. A forced
arm is stopped at four times the dispatcher's call (at least 60 s), past which it is not the
fastest. Guard rows run M40's command line; panel rows and rungs run under the discovery
tier's explicit limits (`tools/campaign_manifest.py flags --tier discovery`).

Package 0's forced-route arms (#1803) had not landed when the count began, so the forced arms
are `m34_matrix`'s own. Its forced signature arm is not option for option the engine the dispatcher configures:
on rows where both take the signature route at the same team they differ by up to 1.3× in
either direction, which is why a regret can read 0.78. A regret within about 1.3× of 1 on a
signature row is therefore not evidence of a misroute.

**Read:** M40's guard rows at BabyBear (13) and at w59 (4 of 11); MinRank d = 3 at q = 6, 7, 8;
Poseidon2 at Goldilocks, R_P = 0, 1, 2, 3 and a second seed of R_P = 2; Poseidon2 R_P = 0 at
M31 and KoalaBear; dense MQ-8, bilinear 3×3 and Feistel-MiMC at 6–9 rounds. Eight of the rungs
finish in under 0.05 s and are not counted.

**Not read:** five of M41's seven panel rows (`mq-full-13@goldilocks`, `mq-dense-20@m31`,
`bilinear-4x12@babybear`, `mq-full-14@babybear`, `mq-dense-20@gf31`), at any count; seven w59
guard rows beside their forced arms; Poseidon2 R_P = 3 at one worker and at 16 with the
switches off; anything at 64 workers. At 07:08:52Z another session's `bench-reserve` took CPUs
8–39 out of this session's cpuset. Records that overlapped it were set aside (seven w59 guard
rows, one panel cell), and the reads after it ran on the 32 cores left, which every other
session then shared. `count.py` now refuses a cell whose CPUs are not in the cpuset.

## 2. The count

The full table is `research/1805-row-sized-rules/tables.md`. With the switches off,
25 of 95 counted cells are over 1.10×. They are three shapes and some noise:

| Row | Dispatcher's route | 1 | 8 | 16 | 32 | Fastest forced |
|---|---|--:|--:|--:|--:|---|
| Poseidon2 R_P = 1, Goldilocks | signature | 3.1× | 3.8× | 5.0× | 5.9× | F4, 0.06–0.14 s |
| Poseidon2 R_P = 2, Goldilocks | signature | 16.5× | 16.7× | 19.8× | 20.9× | F4, 1.30–7.64 s |
| Poseidon2 R_P = 2, second seed | signature | 10.6× | 17.0× | 20.1× | – | F4, 1.44–8.44 s |
| Poseidon2 R_P = 3, Goldilocks | signature, then F4 after `TooManyLiveBytes` | – | 2.7× | – | 4.4× | F4, 134.9–330.8 s |
| Poseidon2 R_P = 0, M31 | signature | 15.1× | 25.2× | 24.5× | – | F4, 0.52–2.38 s |
| MinRank d = 3, q = 6 | F4, `Small` | 4.9× | 6.2× | 5.5× | 5.2× | signature, 0.08–0.46 s |

- **Poseidon2 is on the wrong engine at every rung, not only the one it abandons.** At R_P = 2
  the signature route takes 27.1 s at 32 workers and peaks at 15 GB of live storage where F4
  takes 1.30 s. At R_P = 3 the attempt is abandoned on the tier's live bytes and F4 then
  finishes: 897.5 s at 8 workers against 330.8 s for F4 alone, and 596.4 s at 32 against
  134.9 s. So the question #1769 asks, when to abandon, has the answer *before starting*.
- **Narrow is not small.** MinRank d = 3, q = 6 has five variables and 6,930 terms. The
  dispatcher's `Small` rule reads the variable count alone, sends it to F4, and loses 5×. At
  q = 7 and q = 8 (six and seven variables) the dispatcher takes the signature route and is
  within 1.09× at every count (q = 8: 63.1 s, 35.6 s and 19.3 s at 8, 16 and 32
  workers; F4 stopped at four times that).
- **The team.** On the guard rows the dispatcher's call at 16 or 32 workers is within 1.05× of
  its own best at a smaller count on every row but two: `eco-12@babybear` (0.41 s at 8, 0.54 s
  at 32, 1.31×), whose w59 twin does not show it (0.71, 0.64, 0.63 s), and
  `gen-chandrasekhar-h-11@w59` (0.42 s at 8, 0.47 s at 16, 1.10×). The other cells over
  1.10× on guard rows are one-off readings on calls under a second
  (`gen-chandrasekhar-h-11@babybear` at one worker, 1.37×, where both arms are the same code).
  That is the whole case for a different team rule on these rows, and §4 measures it.

Every completed arm of every row returned one basis digest.

## 3. The rules

Four switches on `SignatureTuning` (`F4Options::signature`), each off by default; with all
four off no route, team or limit differs from `654fca59`.

| Switch | Rule | Replaces |
|---|---|---|
| `sparse_high_degree` | an input whose nonlinear generators all have degree at least 5 and which holds under 1% of a dense input's terms goes to conventional F4 (`ShippingReason::SparseHighDegree`) | starting a signature attempt and abandoning it on live bytes (#1769) |
| `narrow_by_terms` | an input in fewer than six variables is `Small` only under 1,000 terms | `Small` on the variable count alone |
| `resident_live_share` | under a stated ceiling a spent live share starts a watch of resident memory and is not itself a stop (§5) | the fallback at C/8 live bytes (#1759) |
| `team_by_work = Some(entries)` | the engine holds its batches to eight workers until the run has built `entries` matrix entries | the cap at eight for inputs under 10 variables and 1,000 terms (#1784) |

`sparse_high_degree` is fitted to one family. The Poseidon2 models it moves have 9–18
variables, every generator of degree 5 (M31) or 7 (Goldilocks), and 0.02–0.08% of a dense
input's terms. Poseidon2 at KoalaBear (degree 3, a rung of milliseconds), Feistel-MiMC (degree
3, 3%), Noon (degree 3, 4.5%) and every guard row fail the degree test. No dense high-degree row and no sparse low-degree row is moved, and no
row outside Poseidon2 was found that the rule moves, so its thresholds are bounded on one side
only.

## 4. With the switches on

Rows whose route changes with `sparse_high_degree`, `narrow_by_terms` and `resident_live_share`
on. No other row read changes route, and no guard row does. The MinRank rows are the `on` arm
at `9d2dadd9`, with its own dispatcher and forced signature arm interleaved. The Poseidon2 rows
are the `rules` arm at `eb17d871`, which also sets `team_by_work`; that switch acts inside the
signature engine and these rows do not reach it.

| Row | Count | Off | On | Fastest forced | Regret on |
|---|--:|---|---|--:|--:|
| MinRank q = 6 | 1 / 8 / 16 / 32 | F4 `Small`: 2.25, 0.59, 0.49, 0.58 s | signature: 0.46, 0.10, 0.09, 0.11 s | 0.46, 0.11, 0.10, 0.13 s | 1.00, 0.91, 0.90, 0.85 |
| Poseidon2 R_P = 1 | 1 / 8 / 16 / 32 | signature: 0.43, 0.42, 0.29, 0.34 s | F4: 0.09, 0.05, 0.06, 0.06 s | 0.14, 0.11, 0.06, 0.06 s | 0.65, 0.42, 0.98, 1.02 |
| Poseidon2 R_P = 2 | 1 / 8 / 16 / 32 | signature: 125.9, 30.9, 28.5, 27.1 s | F4: 8.41, 1.74, 1.42, 1.28 s | 7.64, 1.85, 1.44, 1.30 s | 1.10, 0.94, 0.99, 0.99 |
| Poseidon2 R_P = 3 | 8 / 16 / 32 | signature then F4: 897.5 s, –, 596.4 s | F4: 346.2, 221.5, 138.0 s | 330.8 s, –, 134.9 s | 1.05, –, 1.02 |
| Poseidon2 R_P = 0, M31 | 8 | signature: 13.0 s | F4: 0.59 s | 0.52 s | 1.14 |
| Poseidon2 R_P = 2, second seed | 8 | signature: 33.2 s | F4: 1.86 s | 1.95 s | 0.95 |

MinRank q = 8, where the switches change nothing, read 64.6, 40.7 and 23.9 s with them on
against 64.4, 41.1 and 23.7 s off in the same session (0.99–1.01×).

**The 1.10× rule is not shown here.** Against the count's forced arms, which are an earlier
session's, five of the seven `on` cells are over 1.10×: q = 8 at 16 and 32 workers (1.17×,
1.13×) and q = 6 at 8, 16 and 32 (1.20×, 1.13×, 1.37×, on calls of 0.1 s). That is the session
after the reservation and not the rule. The same q = 8 cells with the switches off read 1.18×
and 1.12×, and the forced signature arm of the later session reads 1.17–1.55× against its own
earlier cells on q = 6. M31 R_P = 0 at 1.14× and Goldilocks R_P = 2 at one worker at 1.10× are
likewise two reads of the F4 route. What these reads do show is that with the three switches
on the dispatcher takes the route of the fastest forced arm in every counted cell.

**The work-sized team is rejected.** One initial experiment and one corrective iteration:

1. *Initial* (`4af52e3d`): a batch starts on eight workers while the run has built fewer
   than the threshold. MinRank q = 7 at 16 workers, 1.48 s uncapped, took 2.02 s at a
   threshold of 2^26 entries and 1.68 s at 2^24: the batch that crosses the threshold is the
   large one, and it ran on eight.
2. *Corrective* (`eb17d871`): that batch eliminates on the caller's count, threshold 2^24. At
   16 workers the 13 BabyBear guard rows then read 0.93–1.08× of the dispatcher. At 32
   workers, both arms interleaved from one binary on the same cores, the 24 guard rows read a
   geometric mean of 1.079× (0.86–1.76×), slower on 17 rows and by more than 2% on 16.
   `eco-12@babybear`, the row the rule was for, gains (0.54 → 0.46 s). The rows that lose most
   are those whose whole run is near the threshold and which do use 32 workers:
   `mq-full-11@w59` 0.29 → 0.51 s, `katsura-12@w59` 0.41 → 0.56 s, `mq-full-12@w59`
   1.11 → 1.35 s. MinRank q = 7 goes from 0.87 to 1.16 s, and q = 8, a run of billions of
   entries, read 27.7 s after 19.3 s for the dispatcher in the same chain.

Matrix entries do not separate the row that wants eight workers from the rows that want 32:
`eco-12` builds 14.2 M entries and `mq-full-11` 16.1 M. The guard bar is 1.02×, the direction
is against the rule on 17 of 24 rows, the loss on q = 8 is not explained by a threshold the run
passes in its first batches, and a second corrective iteration is outside the package. The switch stays in the tree so that the pinned read can confirm the reject, and
the PR that confirms it removes `team_by_work`, `SIGNATURE_TEAM_WORK` and
`SigF4Statistics::small_team_batches`. #1784's cap (#1796) is untouched and still waits for
its own pinned read.

## 5. The derived live share

Under a ceiling C with nothing else stated, `ResourcePolicy` gives live storage C/8 and stops
the process at 3C/4 resident. With `resident_live_share` on, a signature batch that passes C/8
of live bytes reads resident memory instead and stops only at 15C/16; a batch starts only
under 13C/16, which leaves the two matrix sides; and that stop falls back to conventional F4
as `TooManyLiveBytes` does today. With no ceiling stated nothing changes.

Dense MQ-15 (`mq-full-15-s0`), 8 workers, only `--memory-ceiling 64G` stated:

| Field | Switch off | Switch on | Peak RSS on |
|---|---|---|--:|
| M31 | stopped at 1,453 s, `TooManyNonzeros` after the fallback (#1759, at `8acc419b`) | complete, signature route, 9,741 elements, 337 s | 43.0 GiB |
| BabyBear | not read | complete, signature route, 9,741 elements, 372 s | 39.5 GiB |
| Goldilocks | not read | complete, signature route, 9,741 elements (1,076 s, partly unpinned) | 45.3 GiB |
| w59 | not read | complete, signature route, 9,741 elements, 955 s | 45.3 GiB |

The switch-off cells at three fields were not read here; #1759 read M31 only.

**The switch alone makes Poseidon2 R_P = 3 worse under a ceiling.** With only the ceiling and
this switch, the signature attempt that C/8 used to cut short runs until resident memory
stops it, and the fallback then stops too: a typed `MemoryCeilingExceeded` at 1,387 s, peak
RSS 60.4 GiB under the 64 GiB ceiling. That meets the letter of the plan's rule (a typed stop
under the ceiling) on a rung that completes under the tier's explicit limits, so
`resident_live_share` should not be adopted without `sparse_high_degree`. With both on the
dispatcher goes straight to F4 and the rung completes in 311 s with a peak of 7.5 GiB.

Not done from #1759: its item 1, a fit of resident memory to live bytes per route, is replaced
by reading resident memory directly; its item 3, conventional F4's nonzero cap (C/16), is
untouched, and no row here reached it; the Noon-11 and `sd-fee-2` re-reads of its item 4 were
not taken.

## 6. Equality

`grobner::sigf4::equality_corpus` runs every row with the four switches on and a ceiling of
2^40 bytes beside the same row with them off, and compares the bases:
`test_the_row_sized_rules_keep_every_basis_on_the_quick_corpus` in PR CI and
`..._on_the_nightly_corpus` nightly. Both pass at `9d2dadd9`, as does the existing nightly
corpus with the switches off. Every completed arm of every row in the count returned one
digest per row.

## 7. What adoption needs

The default flip is its own PR and is not merged on these figures. Its pinned read:

1. **The regret rule** on every panel row at every count, with package 0's forced-route arms
   (#1803): the five panel rows not read here, Poseidon2 R_P = 3 at 16 workers, and 64 workers.
2. **The guards**: no M40 guard row slower than 1.02× of Z0. By construction the three
   proposed switches change no guard row: none has fewer than six variables, none passes the
   degree test, and none states a ceiling. The read confirms it.
3. **The derived share** on package A's ladders: every rung that completes under the tier's
   explicit limits completes with only the ceiling stated, or stops typed under it; and the
   three switch-off cells of §5.
4. **A second family for `sparse_high_degree`**, or the statement that it is a Poseidon2 rule.
   Poseidon2 R_P = 2 at M31 (18 variables) did not return within its wall at one worker on the
   signature route and was not read on F4.

Last commit that carries the count's forced-arm convention: `9d2dadd9`. Package 0's arms
replace `count.py` for the pinned read; `research/1805-row-sized-rules/` leaves with it.
