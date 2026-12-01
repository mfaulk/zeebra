# #1333: the M36 panel

This is the panel of plan §5 ([`MILESTONE-PROBABILISTIC-SOLVING.md`](../../docs/MILESTONE-PROBABILISTIC-SOLVING.md)),
proposed for package A (#1321) to freeze. [`panel.json`](panel.json) declares it, and
[`catalog.py`](catalog.py) builds its `corpus-instance-v1` records. Every record digest is in
[`catalog-digests.json`](catalog-digests.json). The catalog is rebuilt rather than committed:

```sh
python3 research/1333-m36-panel/catalog.py build --qualify <m33_qualify> --out catalog.json
python3 research/1333-m36-panel/catalog.py rows            # the scoreboard rows, checked against the families
python3 research/1333-m36-panel/test_catalog.py
```

`catalog.py --panel-dir DIR <subcommand>` builds another panel from the same generators. M37's is
[`research/1424-m37-panel`](../1424-m37-panel/README.md) (#1424), which names two untouched
supports, its own lineage label and a reported field. Without the option everything here is M36's.

`panel.json`'s `rows` is the scoreboard's panel shape (`research/m36-scoreboard`): `id`, `regime`,
`lineage`, `bits`, `split`.

## Fields and generators

There are four fields: 2⁶⁴ − 59 (`w59`), 2⁶⁴ − 353 (`wide64`), Goldilocks and 2³¹ − 1 (`m31`). Every
prime is above 46341, so grobx's default route is probabilistic on every row.

| Regime | Family | Generator |
|---|---|---|
| R1 | Chandrasekhar-H 11–14 | `m34_public_corpus.reduce_record` from the exact M34 input, re-parameterized at n = 14 as #1163 did |
| R2 | Katsura 12–13, Eco 12–14 | `m33_qualify --input-only`. Eco-14 is #1163's transcription of `benchmark_systems::eco`, checked against `m33_qualify`'s Eco-13 first |
| R3 | dense random MQ | `m33_qualify`'s `mq-full-N-s0`. It is the frozen wide-corpus `mq-random-N`; the build asserts this wherever `research/wide-corpus/cases.json` has the row. `mq-full-11-s0` at Goldilocks is the MQ11 of every earlier note |
| R4 | Noon (see below) | `m33_qualify --input-only` |

Each record's `normalized_input_digest` ignores its field label. The 18 records this panel shares
with M34's public catalog, #1162 and #1189 have identical digests: M34's and #1162's `@p64` are
this panel's `@w59`.

## Split

Every row at 2⁶⁴ − 353 is **untouched**, and so are Chandrasekhar-H 14, Katsura-13 and Eco-14 at
2⁶⁴ − 59. That is #1163's confirmation set (M35's untouched R1 and R2 rows) kept as it was, with
its 2⁶⁴ − 353 support extended to R3 and R4. Every other row is **development**. M34's sealed
untouched cohort is not in the panel.

Nothing in this directory reads an untouched row: `counts`, `reference` and `grobx` refuse one.

## Choosing the MQ rungs and the application family (declared before any count was read)

The rule was committed before the first count or time came back. **Laptop times are a band check
only.** The cap is 300 s on the bench host. A development row must complete within half of it,
150 s, on the laptop, on Zeebra's exact route (`m34_matrix --engine adaptive`, one worker) and on
grobx's default route. The margin covers the difference between the hosts.

- **R3.** The candidates are n = 12, 13, 14. Take the two **largest** n for which every
  development row (2⁶⁴ − 59, Goldilocks, 2³¹ − 1) passes the band check on both sides. If only one
  passes, the panel takes it and says so.
- **R4.** The plan wants one public application-derived family from the AO-field panel (#1189). That
  panel marks only Chandrasekhar-H as application-derived, and Chandrasekhar-H is R1 already. Its
  arithmetization-oriented permutation models (#1189 item 2) wait on an owner decision. The other
  public family there with an application origin is **Noon**, Noonburg's neural-network model, a
  mixed-degree system. The candidates are Noon 9, 10, 11. Take every rung whose development rows
  pass the band check on both sides, and at least two. If fewer than two pass, R4 is reported as
  undecided and the alternative below is offered instead.
- **Alternative for R4, for A to decide.** Chandrasekhar-H at BabyBear and KoalaBear, the
  application-derived rows of #1189 at its own fields. That repeats R1's lineage at fields outside
  §5's list.
- **Counts justify the ladder.** Each chosen rung's counts must grow on the rung below: reducer
  rows, largest matrix, coefficient products and peak nonzeros. They come from `sig_f4_study
  --engine sigf4`, the signature route that `adaptive` takes on these rows.

## What the rule chose

The figures are in [`tables.md`](tables.md), built from [`records/`](records/). They are
development rows only, on the laptop.

- **R3 is MQ11 and MQ12.** Only one rung passed, as the rule allows. At n = 13 and 14, Zeebra's
  exact route stops on the shipping 512 MB live-entry budget at every field. That is a
  `TooManyLiveBytes` fallback, 45–108 s into the call. grobx reaches the 300 s cap at both 64-bit
  fields and completes at 2³¹ − 1 in 13 s and 91 s. The counts step up from MQ11 to MQ12: reducer
  rows 11.5 k → 22.7 k, the largest matrix 2130 × 3836 → 3783 × 7382, coefficient products
  1.74 G → 12.3 G, and peak interreduction nonzeros 1.27 M → 4.88 M. MQ13 and MQ14 stay in the
  catalog as **frontier** rows, digested but not scored.
- **R4 is Noon 9 and 10.** Both pass on both sides. Noon 11 stops on the same budget, 11 s in,
  while grobx completes it in 78–199 s, so it is frontier. The counts step up from Noon 9 to
  Noon 10: reducer rows 371 k → 1.71 M, products 0.02 G → 0.13 G, and peak nonzeros 2.8 M →
  17.4 M. Noon 9 is small (under 1 s on both sides); R4 has no rung between 10 and the frontier.
- **The frontier inside R1 and R2.** Chandrasekhar-H 14 and Eco-14 at Goldilocks and 2³¹ − 1 stop
  on the same budget. Package G owns this (#1291, #1186). The rows are §5's and stay scored. An
  incomplete row is a miss, which is the plan's own §2 item 3.
- **Correctness.** On the 11 ladder rows that completed on both sides, Zeebra's signature route
  and grobx gave the same `basis_m33` digest.

## Exact reference digests (item 4)

`catalog.py reference` runs `m34_matrix --engine adaptive` at one worker on every development row.
It records the `reduced-basis-v1` digest (`basis_sha256`) that the scoreboard and the
seed-agreement set (#1334) compare against. `tables.md` lists them all: 32 of 45 development rows
have one, frontier rows included. The other 13 stop on the live-entry budget, as above. Of the 36
scored development rows, 32 have a reference; the 4 without one are Chandrasekhar-H 14 and Eco-14
at Goldilocks and 2³¹ − 1. Untouched rows have no reference
here; A computes theirs in its own read.
