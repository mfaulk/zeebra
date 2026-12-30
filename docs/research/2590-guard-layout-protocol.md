# #2590: a guard protocol that separates a binary-layout move from an engine regression

**Verdict:** adopted as the guard gate from M48 on ([protocol §7.6](external-comparison-protocol.md#76-a-guard-cell-a-layout-move-is-not-an-engine-regression-2590), [`MILESTONE-PRODUCT-RATE.md`](../MILESTONE-PRODUCT-RATE.md) §4), decided by `tools/guard_protocol.py`. A tree is linked three times from one compile, the release link and two with its function sections shuffled; a cell over 1.015 on its default links is decided on the geometric mean of the three links against Z0's three, against a limit the measured layout floor sets. Relinking Z0 alone, with no change to the code, moves a guard row at 8 workers by up to 1.020 between two of its links (`mq-full-12-s0@babybear`), and three of the 24 rows by more than 1.015: M46's 2% excesses are the size of a layout move, now measured and not inferred. The development floor at 8 workers is 0.0047 (widest row 0.0110), which puts the layout-read limit at 1.0278. Under the rule M46's final tree would have owed two layout reads (`katsura-13@babybear` at 8 workers, 1.020 [1.014, 1.024], and `noon-9@babybear` at one worker, 1.015 [0.997, 1.019]) and passed every set gate (geometric means 0.986, 0.990 and 0.998). `katsura-13@babybear` at 8 workers is read under the rule against `v0.11.0` by #2624, which carries this issue's second item.
**Measured at:** Z0 of M48, `8c8b6836a0e582c626f75b365193806cadbd0fe6` (tag `v0.12.0`), in three links: `l0` `a4b53f905b4ed8bc9d53fcca1ea6c62343de1758d41ba101945d6bb67dcae387` (the pinned Z0 of #2624, reproduced), `l1` `1233e7af…5fad`, `l2` `e1c034fb…801c`; built by `guard_protocol.py build`, `--release --locked` from a `git archive` into an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`. The M46 replay reads the committed records of #2460 (Z0 `v0.11.0` `4d6333ae`, final tree `fdc3dc22`).
**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs), 2026-12-30, `tools/bench-job` **dev** mode, job `034f40c0a12f`, 8 workers on the `8-23` lane shape, three arms rotated one place a repetition, three repetitions, no retries. A development figure: the publication floor at 1, 8 and 32 workers is #2624's.
**Records:** [`research/2590-guard-protocol/`](../../research/2590-guard-protocol/README.md).
**Issue:** #2590, from M46's integration read (#2460) and [`2555-setup-peak.md`](2555-setup-peak.md).

## 1. Why a second link of each tree

Two binaries of different commits differ in what the engine does and in where the linker put it.
M46 froze twice on a guard cell 0.1–0.4% over the 1.02 bar, on two rows, and #2555 saw one of
those rows move by 1.019 between two trees whose difference is off its route. One ratio of one
pair of binaries cannot say which of the two it measured. Shuffling the function sections of one
compile moves only the second: the same functions at the same sizes, in another order. The
spread among a tree's links is then a layout move and nothing else, and it is measured.

The candidates of the issue were a perturbed link and a noise floor between two builds of one
commit. Two `cargo build`s of one commit into empty target directories are the same bytes
(`l0` reproduced #2624's pinned Z0 bit for bit), so a floor between two builds is a floor of
timing noise alone and says nothing about layout. The shuffled link is the perturbation that
exists.

## 2. The variants are relinks of one compile

`guard_protocol.py build` refuses a variant unless its defined function symbols match `l0`'s in
name and size, and unless their order differs. On Z0 each of the three links defines 202,505
functions totalling 279,701,186 bytes by `nm -S`; the names and sizes are identical across the
three and the order differs. Each relink recompiles the example crate (the library and every
dependency are reused): about 14 minutes at `-j24`, about 45 a tree.

## 3. The floor at 8 workers

`guard_protocol.py manifest floor --workers 8 --mode dev` read Z0's three links on the 24 rows, three
repetitions, 216 attempts, none flagged, 0.23 h of child wall, every row one basis digest across
the three links. The full table is [`floor.md`](../../research/2590-guard-protocol/floor.md).

| | 8 workers |
|---|--:|
| Floor `s` (root mean over rows of the variance of the log arm medians) | 0.0047 |
| Widest row's spread | 0.0110 (`mq-full-12-s0@babybear`) |
| Median over rows of widest ÷ narrowest link | 1.0069 |
| Rows whose links span more than 1.01 / 1.015 / 1.02 | 6 / 3 / 1 |
| Layout-read limit, `min(1.02 · exp(2 · s · √(2/3)), 1.05)` | 1.0278 |

The rows that move most are `mq-full-12-s0` (1.0202), `eco-14` (1.0160),
`gen-chandrasekhar-h-14` (1.0153), `noon-9` (1.0137) and `katsura-12` (1.0117), all at BabyBear.
`katsura-12@babybear`, the row #2555 saw move by 1.019 between two trees, spans 1.012 here
between links of one compile; `katsura-13@babybear`, M46's last cell over, spans 1.009. A guard
cell's default-link ratio therefore carries a layout term of about 1–2% on a fifth of the rows,
which is the size of every excess M46 froze on.

The figure is a development read: a median of three repetitions in each arm, beside another dev
job on a neighbouring lane, so the floor contains timing noise and is no smaller for it. #2624
reads the publication floor at 1, 8 and 32 workers on CCDs it reserves, and that floor, not this
one, is the one M48's gate uses.

## 4. M46's guards replayed under the rule

`guard_protocol.py due research/2460-integration/records-s1.jsonl.gz --num final --den z0`
prints `babybear/katsura-13:8,babybear/noon-9:1`: the two cells over 1.015 on their default
links. Every other cell of the 72 passes at the screen. The set gates, the geometric mean of the
default-link ratios a worker count, are 0.9863 at one worker, 0.9903 at 8 and 0.9977 at 32 in the
first session (0.9962 at 32 in the second), all under 1.01. The rule would have asked for two
layout reads of six arms and nine repetitions each, about 140 s of child wall at 8 workers
and 105 s at one by M46's attempt walls, where M46 froze a tree and re-read it.

## 5. What the rule does not settle

- It reads three layouts, so the smallest regression it can call on one cell is its limit; the
  set gate bounds a smaller shift that every row carries.
- A cell under 1.015 on its default links passes without a layout read, so a regression a
  favourable layout hides is caught only by the set.
- The shuffle moves functions, not data, and leaves inlining alone; a change that alters
  inlining is an engine change under this rule.
