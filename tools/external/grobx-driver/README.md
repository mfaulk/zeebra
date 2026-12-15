# Pinned grobx subprocess driver

This isolated **GPL-3.0-only** workspace links grobx at
`0ac297af76c594162e0de80578be9a84e0d3d795` (grobx 0.202.1, tag `v0.202.1`). It contains original integration code and
copies no engine/checker implementation into Zeebra's MIT library. The root crate has no new
runtime dependency. The upstream license is available in the pinned Git checkout; distributing
the executable requires satisfying its GPL terms and those of its dependencies.

The pin moved from 0.73.3 (`1854835d`) to 0.155.1 (`8005a2a1`) in #987, and to 0.202.1 in #1549.
Committed cohorts measured at an earlier pin still replay: `wide-corpus.py` keeps all three in
`PUBLISHED_REVISIONS`, which replays accept, while a live run accepts only the current `REVISIONS`
entry. Every figure in M33 to M37 is against 0.155.1. To rebuild that driver, take this directory
from the commit before #1549 (`git archive 02487dce tools/external/grobx-driver`).

**What 0.202.1 changed for the driver (#1549).**

- grobx computes on several threads, and its own default is every thread of the machine. The
  driver requires `workers` and passes it as `Threads::Count`; it never takes the default.
- `exact_reduction` (optional boolean, default false) sets `Options::exact_reduction`: no row is
  ruled zero by a random draw. It is unmodified grobx, where M36's and M37's exact arm was the
  modified build in [`research/m36-gates/`](research/m36-gates/), which patches 0.155.1 only.
- `checker_error` (optional number, `mode: certified` only, default 0) is the checker's error
  bound. 0 is the exact checker; a value in (0, 1) is `CheckerMode::Bounded`.
- A stop and a checker rejection are errors in grobx's API now. The reply keeps contract 1's
  `stopped`, `certified` and `flaw` fields with the same meaning, so one reader takes both pins.
- The checker's parser is no longer public, so there is no `checker_echoes` and no cross-check of
  two parsers. `generator_echoes` remains and is compared with the original as before.
- `rss_bytes` still sets grobx's memory ceiling, which at this pin bounds the bytes grobx holds
  from its allocator and not the process's resident set.
- The reply adds `threads`, `exact_reduction`, `checker_error` and `stats` (grobx's `rounds`,
  `reduced` and `zero`). `input_sha256` is the SHA-256 of `input_text`, as before.
  `checker_error` echoes the request's value and is `null` when none was sent (the exact checker,
  which `checker` names): a default `0.0` was a float, which Zeebra's adapter does not parse, so
  every certified live run was refused from #1578 until #2135.

**The bounded checker arm (#1566).** At this pin the checker rules on the derivation, not on the
cofactors, so it needs none:

- `cofactors` (optional boolean, `mode: certified` only, default true) sets `Options::cofactors`.
  The bounded checker arm sends `cofactors: false` with `checker_error` ε: grobx's default
  reduction, then the bounded checker. Tracking cofactors would also keep grobx off its hand-over
  to plain F4, which no raw arm is kept off.
- Every reply states its guarantee in the classes of `research/m36-scoreboard/scoreboard.py`:
  `guarantee` is `exact`, `probabilistic, bound stated` or `probabilistic, no bound stated`, and
  `failure_bound` is the stated whole-call bound (a number), or null where none is stated. The
  bounded checker over the default reduction is `probabilistic, bound stated` with
  `failure_bound` ε, the class of Zeebra's probabilistic route (`m34_matrix --engine mc`): a wrong
  result is certified with probability at most ε, over draws from the operating system's random
  source, which the fixed seed does not fix. The raw default is `no bound stated`; the exact
  checker, and `exact_reduction` with or without a checker, are `exact`.
- `checker` is the checker grobx ran, `exact` or `bounded` (null in raw mode): a bound below
  2⁻²⁵⁶ is grobx's exact checker. `cofactor_tracking` echoes `cofactors`.

```sh
tools/external/provision-grobx.sh
. tools/external/env.sh
```

The provisioner pins Rust 1.99.1 and Cargo.lock, builds with `--release` (#1459) and
`x86-64-v3` and `CARGO_INCREMENTAL=0`, and installs a copy of the binary under
`$ZEEBRA_EXT_PREFIX/bin`, so sweeping the build directory does not break it. Override the target with
`ZEEBRA_GROBX_TARGET` (default `/buildcache/cargo-target/zeebra-grobx`). Build and temporary output
stay off the system drive. The driver sets upstream's `grobx::Allocator`, which at this pin hands
every request to the system allocator and only reports requests of 1 GiB or more, so grobx and
Zeebra run on the same allocator. Build metadata hashes source, manifest, lock, toolchain,
compiler and effective settings; `--version` emits it, while `--startup` measures loader cost.

Until #1403 the identity's `allocator` field read `grobx::Allocator (mimalloc small blocks; system
large blocks)`, and Zeebra's adapter recorded `allocator=grobx-small-blocks`. That described the
0.73.3 pin, whose lockfile carries mimalloc, not 0.155.1. Every 0.155.1 record made before the fix
carries the old string and the old build identity, since `src/main.rs` is hashed into it; the
binaries themselves used the system allocator throughout.

Contract 2 accepts one JSON file: `variables` (ordered names; any count, the 128 cap this
adapter once had was its own and not grobx's, #1855), `modulus` (u64 prime), `order`
(`grevlex` or `lex`), `generators` (expanded polynomial strings), `workers` (a positive thread
count), `mode`
(`raw` or `certified`), `wall_ns` (internal deadline), optional `rss_bytes`, optional
`digest_only` (boolean, default false) and optional `lex_route` (`auto`, the default, or `f4`;
#1127). `f4` needs `order: lex` and two or more variables and calls grobx with
`Block(vec![1; n-1])`, which is exactly lex: one variable per block. grobx runs a block order by F4
in that order, with no grevlex run and no FGLM. It is the F4-lex route grobx's own `lex` takes only
past D = 65535, minus that route's grevlex prelude, and its comparator reads exponents one at a
time. Every reply echoes `lex_route` and the `grobx_order` it called. Zeebra's library adapter
(`GrobxSolver`) still asks for one thread only. Seed is fixed at zero and the complete engine
report retains signatures, handovers, field kernel, orders and phases.

Before solving, each original generator is parsed separately by the engine, preserving
positions, duplicates and zeroes. It returns monic nonzero generator echoes; the adapter checks
each against the original up to a nonzero field scalar, using exact modular
cross-products and explicit variable tokens. This normalization is diagnostic only: computation
receives the original generator list and ordered header unchanged. The original request, exact
text and text SHA-256 are retained. The engine's report independently supplies its parsed
variable count and characteristic.

`parse_ns` includes those parser checks. `solve_ns` surrounds the whole upstream call: raw mode
computes a reduced basis, certified mode additionally tracks cofactors, writes them and performs
exact independent checking. JSON decoding, final output and parser work remain in process wall.
A certified result requires `certified=true`, no stop, a complete basis and completed report;
`null`, rejection and resource exhaustion are not answers. Raw and certified IDs/limits differ,
so the board cannot silently compare certified cost with raw computation. Certificate/report text
is retained in the per-attempt artifact. The Linux child self high-water snapshot complements
supervisor RSS sampling; the internal memory/deadline checks do not replace the external watchdog.

**Plain-only route (#1332).** Optional `signatures` (boolean, default true) sets grobx's public
`Params.signatures`. `false` is unmodified grobx on its plain F4 route, M36's like-for-like control for
Zeebra's conventional Monte Carlo route. Every `run` line in the report then reads `engine=plain
engine-by=signatures-off`. The random-tests-off arm is a separate, modified build:
[`research/m36-gates/`](research/m36-gates/).

**Digest-only replies (#1020).** With `digest_only: true` the reply's `basis` and `cofactors` are
`null`; it carries `basis_m33`, the `m33-basis-v1` digest of the basis text (the one
`tools/external/basis_digest.py` computes, and `research/m33-baseline/admission.py::grobx_digest`
reads in place of the text), its cost `basis_m33_ns`, and the texts' lengths `basis_bytes` and
`cofactors_bytes`. Certification is unchanged: the checker still rules inside `solve_ns`, and
`certified`, `flaw`, `stopped` and `report` are reported as before. The digest is computed after
`solve_ns` stops, so it is in process wall but not in-process solve time. grobx's API returns the
basis only as text, so its own render stays inside `solve_ns`; what leaves process wall is the JSON
encoding and printing of the texts — Eco-12's certified pair gzips to 1.70 GB, past `tools/bench-job`'s
1 GiB default output budget. A full reply carries no `basis_m33`.

A digest-only reply also carries `basis_reduced_v1` (#1476), the `reduced-basis-v1` digest that
`tools/m34_public_corpus.py basis_digest` computes and Zeebra's `m34_matrix` reports as
`basis_sha256`. The scoreboards (`research/m36-scoreboard/`, `research/m37-scoreboard/`) send every
grobx request digest-only and compare that field, so their journals hold no basis text. Every reply,
full or not, carries `call_peak_rss_bytes`: the process high-water mark when grobx returned, before
the reply is digested, encoded or printed. `kernel_peak_rss_bytes` is read after those.

```sh
CARGO_TARGET_DIR=/buildcache/cargo-target/grobx-driver-tests \
  cargo test --locked --manifest-path tools/external/grobx-driver/Cargo.toml
```

`.github/workflows/grobx-driver.yml` checks locked driver tests, Clippy and formatting separately;
normal root builds never fetch upstream. Root adapter unit tests need no external executable;
the ignored live test requires this pinned driver and Singular.

Large retained cofactor literals are stored losslessly in gzip sidecars by the cohort tool.
`python3 tools/external/proof_artifacts.py COHORT.json.gz INDEX` restores the original response,
checking its content hash; the cohort's prefix and suffix preserve the exact original JSON bytes.

For the separately identified #713 passive-counter build, see
[`research/README.md`](research/README.md). It preserves the stock provisioner and adapter contract;
its opt-in diagnostics are research artifacts, not a replacement competitive-board engine.

The optional [passive-counter research workspace](research/README.md) builds a
separately identified copy for trajectory studies. It leaves this pinned driver
and normal provisioner unchanged, supports same-binary counters-on/off controls,
and reports explicitly bounded matrix storage snapshots. Its GPL source/recipe
hashes remain separate from Zeebra's MIT library; it is not installed over the
ordinary comparand.
