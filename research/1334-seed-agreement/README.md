# #1334: seed and digest agreement for the probabilistic routes

**Measured at:** `ece01cda` (#1326's contract, #1375's screening, #1378's `mc` arm) plus the
`screening` counts this issue adds. Release profile (thin LTO), macOS aarch64.

The selection probe ran at `fcef1bbb`, before #1326. The set checks agreement and bounds. Its times
are not measurements.

Plan §6 says every probabilistic basis in the M36 campaign must equal the exact basis by digest at
three seeds. §8 rule 8 moves that check off the bench host. This set does it:

```sh
cargo build --release --example m34_matrix
python3 research/1334-seed-agreement/agreement.py run --binary target/release/examples/m34_matrix
python3 research/1334-seed-agreement/agreement.py check records/laptop.jsonl.gz   # replay a run
python3 research/1334-seed-agreement/test_agreement.py
```

It runs in the nightly research matrix as `seed-agreement` (`tools/ci-research.sh`), not in PR CI.

## What it checks

`run` solves every row in `ROWS` with every arm in `ARMS` at seeds 1, 2 and 3 and at 1 and 4
workers. It exits 1 if any attempt:

- did not complete;
- ran at a seed other than the fixed one asked for;
- returned a basis whose `reduced-basis-v1` digest is not #1333's exact reference
  (`research/1333-m36-panel/records/reference.jsonl.gz`); or
- stated no `failure_bound`, or one weaker than the plan's target: 2⁻³² at the 64-bit primes,
  2⁻³⁰ at 2³¹ − 1. The targets are `research/m36-scoreboard`'s `BOUND_TARGET`.

A missing cell is a failure too. Exit 2 means the harness failed, and it never means a pass.

**Adding an arm is one line in `ARMS`:** the `m34_matrix` arguments that select it. The harness
appends `--seed` and `--workers`. The handover (#1324), the signature mode (#1323) and parallel
screening (#1325) join that way when they exist.

The one arm today is `f4-monte-carlo`. It is #1321's `m34_matrix --engine mc --seed S` (#1378):
`f4_monte_carlo` with `MonteCarloZeros::new(S)`. That arm prints:

- `failure_bound`, which is #1326's `wrong_output_bound()` as decimal text;
- `seed` and `seed_source`;
- `failed_blocks`;
- `screening`, which this issue added: the always-on block, discard and ruled-zero counts.

## Rows

[`catalog.json`](catalog.json) holds #1333's records for the set's rows, and the tests check them
against `catalog-digests.json`. They are development rows only.

`f4_monte_carlo` always runs conventional F4, so a panel row is laptop-sized only if conventional
F4 completes it. One seed-1 attempt at one worker and a 60 s cap was run on every scored development
row with a reference, smallest first. The probe stopped after 28 rows, because the remainder are
larger. The result is in [`records/selection-probe.jsonl.gz`](records/selection-probe.jsonl.gz).

- **Completed within 20 s, taken:** Chandrasekhar-H 11, Eco-12 and MQ11, at 2⁶⁴ − 59, Goldilocks
  and 2³¹ − 1. That is 9 rows covering R1, R2 and R3.
- **Completed, too slow for a nightly runner:** Katsura-12 (24–32 s), and Eco-13 at 2³¹ − 1
  (52 s).
- **Stopped under conventional F4's shipping limits:**
  - Noon 9 and Chandrasekhar-H 12, 13: 32 M nonzeros.
  - Noon 10: 200 k columns.
  - Katsura-13: 32 M nonzeros.
  - Eco-13 at 64 bits: the interreduction time budget.

  The signature route completes all of these, so R4 has no row here until a signature-route arm
  (#1323) joins.

## Result

[`records/laptop.jsonl.gz`](records/laptop.jsonl.gz) is green: 54 attempts, 0 failures. Every
basis equals the exact reference.

- **Bounds:** `failure_bound` is 2⁻³² on every attempt. That is `MonteCarloZeros::new`'s
  failure-indexed `δ` (#1309 Theorem 3), fixed before the run. It meets the 64-bit target exactly and
  clears the 31-bit one by a factor of 4.
- **Screening ran on every attempt:** each one discarded at least 42 blocks and ruled
  6.3 k–16.4 k rows zero unreduced, so agreement here is not the exact route by another name.
  Up to 90 tests failed per call, and test strength reached 2.
- The whole set is about 90 s of solver time on the laptop.
