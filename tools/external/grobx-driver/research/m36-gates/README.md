# grobx control arms for M36 (#1332)

M36's scores need two grobx arms beside the default and certified routes. Everything here belongs
to the parent **GPL-3.0-only** driver workspace. No grobx source enters the MIT library.

| Arm | Build | What it is |
|---|---|---|
| `grobx-plain` | the normal driver, unmodified grobx | request key `signatures: false`, grobx's public `Params.signatures`; the control for Zeebra's conventional Monte Carlo route |
| `grobx-gated` | this directory's build, **modified** | every random test closed; the exact arm for scores Q2 and Q4 |

## The gate

The #714 gates are ported from grobx 0.73.3 to the M33 pin, 0.155.1 (`8005a2a`). The gate closes
every random test 0.155.1 has, each at the predicate that grobx's reduction and its call report
both decide by:

| Random test | Predicate |
|---|---|
| plain run: random combinations of rows (and the zero tests of its rows mode) | `matrix::combines_rows` |
| signature run: zero tests of random combinations | `matrix::tests_rows` |
| plain run over GF(2): sketches | `matrix::sketches`, `f4::plain_sketches` |
| a learn run's plain run: zero tests | `f4::learn_tests` |

The overlay changes nothing deterministic: tails, carry and handover keep their own predicates.
The report's `run` line names the mode the run took. With the gate closed that is
`reduce=rows reduce-by=research-gate`, where stock grobx would have written `prime`. Every
coefficient and sketch word drawn from a `Combine` is counted. The driver refuses a closed-gate
solve that drew at all, and every reply carries `research_gates: {random_tests, draws}`. `--version`
and every reply carry `configuration: "modified"` and `research_identity`, whose `digest` is the
arm's patch digest. The scoreboard's manifest records that digest (`--gated-patch`), and `extract`
refuses a reply from any other build.

The gated driver closes the gate by default. `research_random: true` reopens it in the same
binary, which the tests use to check that the gate changes the method and not the answer.

## Build

```sh
# TREE: a clean grobx tree at 8005a2a, cargo's checkout (~/.cargo/git/checkouts/grobx-*/8005a2a)
# or `git -C <checkout> archive 8005a2a | tar -x -C TREE`.
python3 tools/external/grobx-driver/research/m36-gates/provision.py \
  --source TREE --target /buildcache/cargo-target/zeebra-1332-gated --test
```

The provisioner checks the tree against a pinned digest and each edited file against its own,
copies both into the private target, applies `overlay.py` and builds. The build uses the normal
driver's toolchain and its `release` profile (thin LTO, 16 units), with `x86-64-v3` on x86;
`--profile release-fat` builds it with fat LTO at one unit, as M36's was. Build it the way the
Zeebra arm beside it is built (#1459). It prints the binary, its SHA-256
and the identity. `--test` runs the driver's tests with the gate's (`driver-tests.rs`) and the gate
module's own. That last step resolves upstream's whole workspace and may fetch registry metadata,
locked.

## The runner's check

`observe.py::observed(arm, reply)` reads what a reply's run reports, not the flags its request
asked for (#714's rule). A gated reply needs the modified build, a closed gate, zero draws and no
`run` line in a random mode (`combinations`, `tests`, `sketches`). A plain-only reply needs every
run plain with `engine-by=signatures-off`. A stock arm refuses the modified build. The scoreboard
(`research/m36-scoreboard/scoreboard.py`) marks a failing attempt `unobserved`, so it is not a
sample.

## Laptop check (item 4)

`check.py --stock BIN --gated BIN --rows 16` ran the 16 smallest M34 public-corpus rows at 2³¹ − 1
and 2⁶⁴ − 59. On each row, the default route, the plain-only route and the gated build gave the
same `basis_m33` digest, and every reply passed the observed check. This was a correctness check
on macOS (aarch64). The table, with no timings, is [`laptop-check.md`](laptop-check.md). Timings
are package A's (#1321), on the bench host.

```sh
python3 tools/external/grobx-driver/research/m36-gates/test_overlay.py
python3 tools/external/grobx-driver/research/m36-gates/test_observe.py
```
