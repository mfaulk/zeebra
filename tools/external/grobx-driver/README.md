# Pinned grobx subprocess driver

This isolated **GPL-3.0-only** workspace links grobx at
`4062aef6b7e226675071e2732f1f9d59ed50969d` (grobx 0.202.2, tag `v0.202.2`). It contains original integration code and
copies no engine/checker implementation into Zeebra's MIT library. The root crate has no new
runtime dependency. The upstream license is available in the pinned Git checkout; distributing
the executable requires satisfying its GPL terms and those of its dependencies.

The pin moved from 0.73.3 (`1854835d`) to 0.155.1 (`8005a2a1`) in #987, to 0.202.1 (`0ac297af`)
in #1549 and to 0.202.2 in #2304 (*The 0.202.2 pin*, below).
Committed cohorts measured at an earlier pin still replay: `wide-corpus.py` keeps all four in
`PUBLISHED_REVISIONS`, which replays accept, while a live run accepts only the current `REVISIONS`
entry. Every figure in M33 to M37 is against 0.155.1. To rebuild that driver, take this directory
from the commit before #1549 (`git archive 02487dce tools/external/grobx-driver`).

**What 0.202.1 changed for the driver (#1549).** 0.202.2 changes none of it.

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

Contract 2 accepts one JSON file (at most 1 GiB unless `--max-input-bytes` says otherwise; below): `variables` (ordered names; any count, the 128 cap this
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

**Input size and the parse-only path (#2151).** Until #2151 the driver refused any request file
over 8 MiB with `input exceeds the 8 MiB driver limit`, before grobx saw it, which refused the
AIR chain from height 3 on (M43 F, #2138). The requests `comparand_arm` writes for
`poseidon2-air-chain-N@babybear`, and what each build makes of them:

| Height | Request bytes | Variables = generators | M43 pin (`9d23bd71…`) | #1855's build | #2151's build |
|---|---|---|---|---|---|
| 1 | 3,354,796 | 314 | `invalid ordered variables` | solves | solves, same digests |
| 2 | 6,757,855 | 612 | `invalid ordered variables` | solves | solves, same digests |
| 3 | 10,160,914 | 910 | `exceeds the 8 MiB driver limit` | the same | parses and solves |
| 4 | 13,849,175 | 1,208 | `exceeds the 8 MiB driver limit` | the same | parses and solves |

The reader takes at most the ceiling plus one byte, whatever the file's length says, so an
oversized input is refused without being held. The ceiling is 1 GiB by default: the reply echoes
the request and its text and the engine holds its own copy, so a request costs a few times its
size before grobx computes anything.

```sh
grobx-driver [--max-input-bytes N] [--parse-only] REQUEST
grobx-driver --version | --startup
```

- `--max-input-bytes N` sets the ceiling (a positive byte count). Over it the driver exits with
  `input exceeds the N-byte driver limit; raise it with --max-input-bytes`. A file that is not
  UTF-8 or not complete JSON is an error, never an empty request.
- `--parse-only` runs every check and parse a solve makes (the request's fields, each generator's
  engine echo), then grobx's own read of the whole system (`grobx::text::generators`), and stops
  before the computation. Its reply is the identity plus `parse_only: true`, `input_sha256` (the
  value a solve of the same request reports), `input_bytes`, `variables`, `generators`,
  `generator_echoes` (a count), `engine_generators_sha256`, `lex_route`, `grobx_order`,
  `threads`, `parse_ns`, `engine_parse_ns` and `kernel_peak_rss_bytes`. It echoes neither the
  input nor the echoes.

A solve's reply is unchanged, field for field. Without flags the command line is the one
`comparand_arm` and the adapters already send.

**Evidence for #2151** (bench host, loaded, development figures; none is a scored timing):

- `--parse-only` reads heights 1 to 4 in 0.18, 0.46, 0.83 and 1.36 s of process wall, at 41,
  96, 156 and 236 MiB peak. At height 3 `parse_ns` is 668 ms and `engine_parse_ns` 121 ms.
- At height 3 a ceiling of exactly the file's size reads it, one byte less refuses it, and the
  file cut in half is `invalid request JSON: EOF while parsing`.
- Digest parity: a three-variable system at BabyBear returns the same `basis_reduced_v1`,
  `basis_m33`, `input_sha256`, generator echoes, stats and reply fields under the M43 pin and
  under #2151's build; heights 1 and 2 do the same under #1855's build and #2151's.
- A full solve (16 threads, `exact_reduction`, digest only) completes height 3 and height 4, and
  their `basis_reduced_v1` (`3c98edf3…`, `c6e78a0f…`) equal the `basis_sha256` Zeebra reported
  for the same rows in M43's campaign. #2138 runs the scored attempts.

**The build pin.** The change alters the binary, so #2151's build is a new pin recorded beside the
M43 one, not in place of it. Every M40 to M43 figure stays against `9d23bd71…`.

| Pin | Source | Build | Driver `build` | Binary SHA-256 |
|---|---|---|---|---|
| M40 to M43 | this directory at `ddee8418` | `RUSTFLAGS='-C target-cpu=x86-64-v3' cargo build --release --locked` | – | `9d23bd7193018b872bf928b75820413a5d93491a8d0f168f1a88e5135a5dc89f` |
| #2151 | this directory with `src/main.rs` blob `064ddfa6` (PR #2168) | the same, from a `git archive` in an empty target directory, `CARGO_INCREMENTAL=0` | `c87f85a92818…` | `2258840b3910cc08f684cd8623183edee5c96f29ad29a76fc3d8b05f2e456caa` |
| #2163 | this directory with `src/main.rs` blob `e3d24d6a` | the same as #2151's | `4dbd3de38b83…` | `2e6b3ff2e99b916e46954007842a389b11585a54faed573c56c0b05570483865` |
| **0.202.2, M45 (#2304)** | this directory at `0356671a`: #2163's `src/main.rs` with `REVISION`, `Cargo.toml` and `Cargo.lock` at `4062aef6` | the same as #2151's, `-j24` | `c6fcd12b3bda…` | `eba286ec3b996d40e28fb56b6161af3541eee61775be2321a63306b8d36e456d` |

`--version` prints the `build` stamp, which hashes the sources, lock, toolchain, compiler and
flags. The #2151 binary is kept at `/buildcache/cargo-target/zeebra-2151/comparands/grobx-driver`
on the bench host, and the #2163 binary at
`/buildcache/cargo-target/zeebra-2163/comparands/grobx-driver`. #2163's adds `announce_solve`
(above) and nothing else: without the field its replies are #2151's, and on the two-variable
record of `tier_arm`'s tests its `basis_reduced_v1` equals the installed driver's. A comparand
arm whose wall bounds the solve needs it, since an older build killed at the wall is an `error`.
This change installs it over no comparand: `provision-grobx.sh` installs what
the tree holds when someone runs it, and #2138 moves the campaign's comparand to it.

**The 0.202.2 pin (#2304).** grobx 0.202.2 is commit `4062aef6b7e226675071e2732f1f9d59ed50969d`
(tag `v0.202.2`, published 2026-12-03), one commit over `v0.202.1`. That commit changes the C
and Python bindings (`c/`, `python/`, `sage/pyproject.toml`), the documents, `clippy.toml` and the
version in `Cargo.toml` and `Cargo.lock`. It changes no file of the engine (`src/`), and its
release notes say so: "the engine is 0.202.1's: the same bases at the same speed". The driver's
source is therefore #2163's with the revision moved, and one build serves every M45 cell: the
AIR-capable reader (#2151) and the solve announcements (#2163) are both in it, so there is no
separate driver for the AIR chain as there was from M40 to M44.

Three binaries are in the pinned store (`tools/pinned_store.py get <digest>`,
`docs/guide/benchmarking.md`, *The store*), built on the bench host under the publication lock:

| Binary | SHA-256 | Recipe |
|---|---|---|
| `grobx-driver`, the scored comparand | `eba286ec3b996d40e28fb56b6161af3541eee61775be2321a63306b8d36e456d` | the table above |
| `grobx-driver`, the adapter's (`GrobxSolver` refuses any other profile) | `5f4f87abf39f954f6dd4dd1137da81a04c9b779dab8186730e7f9c921708dd28` | `provision-grobx.sh`'s: `--profile release-fat` with the two `CARGO_PROFILE_RELEASE_*` variables, build `e4a3fcc722de…` |
| `comparand_arm`, writes `comparand-arm-v3` | `7256d4c4906055824364d4cd5987488433485637f9b890172226d88706cc548e` | `git archive 559a2b7f`, `cargo build --release --locked --example comparand_arm`, `CARGO_INCREMENTAL=0`, empty target directory |

The 0.202.1 driver of #2163, `2e6b3ff2…`, is in the store too, as the reference these were read
against (bench host, development runs on unreserved CPUs; none is a scored timing):

- `poseidon2-air-chain-1@babybear` and `-2`, the lex requests of #2276 at 8 threads: every reply
  field but the identity is equal under both drivers, `basis_reduced_v1` `326dd2de…` and
  `9fe1dac6…` included.
- `katsura-7@m31` through `comparand_arm` at 8 workers: `basis_sha256` `b1aa119b…` under both,
  and the log holds `solve_started` and `solve_returned`.
- `katsura-13@w59` at one worker takes 35.3 s of `solve_ns`. Under `--wall-s 5` the supervisor
  kills the driver at 5.01 s of process wall and the attempt is `outcome: timeout`,
  `limit: wall_seconds=5`, `solve_returned: false`: the first kill inside a real grobx solve,
  where #2163 tested that path with stand-in commands.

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

**Solve announcements (#2163).** With `announce_solve: true` (boolean, default false) the driver
writes two JSON lines to stderr, each as it happens: `{"event":"solve_started"}` before it calls
grobx, and `{"event":"solve_returned","solve_ns":N,"stopped":S}` when the call returns, `S` being
the reply's `stopped`. The reply on stdout is unchanged. A supervisor that bounds the solve and
not the process (`tier_arm`, `docs/guide/benchmarking.md`, *Comparand arms under a tier*) reads
them to tell a kill inside the solve from a kill during the digest, which the one reply at the
end cannot. A parse-only request announces nothing. A build before #2163 ignores the field.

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
