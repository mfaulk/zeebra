# #2560: half-GCD crossovers and base case, re-swept after #2549

Reported by [`docs/research/2560-half-gcd-resweep.md`](../../docs/research/2560-half-gcd-resweep.md).

**Machine and build.** Apple M4 Pro (aarch64), 48 GB, 14 cores, macOS 15.7.3, rustc 1.95.0,
`--release` with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16` on every
arm, one worker, unpinned and unreserved, 2026-12-27. Another agent was compiling during most
runs (load average 2–9, 24 at the end of `gate-r5.tsv`). Development figures.

**Commits.** `fb4f17b7` is the head of #2549's PR #2558, the base. `df9c06b9` is this change
(tag `measured/2560-half-gcd-resweep`), and `36aad17d` is the same change rebased onto main after
#2558 merged. Each carries the extended `examples/gcd_crossover.rs`.

| File | Built from | What | Rounds |
|---|---|---|--:|
| `sweep-base64/` | `fb4f17b7` | `sweep.sh`: the crossover sweeps with the base case at 64 everywhere; its `base-half-r1.md` used the first base-case list (16–256) | 1 |
| `sweep/` | `df9c06b9`'s base case with the old crossovers (the examples call the unstable routes directly and never read a crossover, so this equals `df9c06b9`) | `sweep.sh`, base case 256 / 256 / 64; `base-half-r*.md` sweeps 32–1024 | 3 |
| `gate-r3.tsv`, `gate-r5.tsv` | before `fb4f17b7`, after `df9c06b9` | `gate.sh`: dispatched `gcd`, `xgcd` and `resultant`, `min_ns` of `reps=3`, arm order alternating per round, outputs compared byte for byte (no `MISMATCH`) | 3, 5 |
| `sweep-rebased/` | `36aad17d`: this change rebased onto `5561ef6b` (main after #2558 and #2564) | `sweep.sh`, as `sweep/` | 1 |
| `bezout-ab/` | `pr` = `fb4f17b7`, `new` = `df9c06b9` | `bezout_crossover` from both binaries, order alternating per round | 2 each |

- `python3 summarize.py sweep` writes `summary-sweep.md`: median [min–max] of each classical ÷
  half-GCD ratio over the rounds.
- `python3 gate.py gate-r5.tsv` writes `summary-gate-r5.md`: after ÷ before per job.
- To re-run: `B=<dir with the three crossover binaries> sweep.sh 3 <out>`, and
  `B=<dir with before/ and after/ univariate_primitives> gate.sh 5 <out.tsv>`.
