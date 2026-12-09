# F4 live budgets after reduced batch rows (#659, #490)

**Verdict:** adopted. The live-budget defaults were raised again in #1186 after a confirmation sweep.

**Measured at:** `577a1678` for the original explicit-cap sweep, `ebb040da` for the new-default
sweep, and `3bf5c35b` for the supervised unbounded probe. Raw records retain the base and patch id
for each normal sweep row. The policy change preserves F4's algebra and the definition of a live
matrix entry. The #1186 section was measured at `4ab1027c` (what each row needs), `ac7e9023` (the
2 GB candidate) and `458eac10` (the confirmation at the present default, tagged
`measured/1186-limits`); the re-reads after the rebase onto `85930476` were at `093936d6`.

**The present default is 187,500,000 live entries and 3,000,000,000 bytes**, set by #1186 and
recorded in [its section](#raised-for-the-limit-only-rows-1186). The sections before it record the
earlier decision, 32,000,000 entries and 512,000,000 bytes, and are kept as written.

## Decision

Raise `F4Options::recommended()` and `default()` to 32,000,000 live entries and 512,000,000 bytes.
Keep `baseline()` at 20,000,000 entries and 320,000,000 bytes. Explicit caller limits remain strict;
`with_live_entries` and `with_live_budget` still set both coupled limits.

The larger completed Anemoi regression target needs 24,011,204 live batch entries. A minimum 25%
margin requires more than 30 million entries; rounding to 32 million leaves 33.3% room. A 25-million cap
would leave only 4.1%. This is a bounded library policy for the measured reduced-row workloads,
not a claim that 32 million covers every system or that this workstation's RAM should be the
library default. Larger systems retain explicit caller-controlled budgets. Both live limits apply
to final matrix interreduction as well.
Over 40-byte BN254 entries the byte limit admits 12,800,000 entries, preserving a common byte
allowance across field widths. These limits do not cap process RSS.

## What the old table got wrong

The original entry count was arbitrary: `057b4b6f` introduced 20 million as a recoverability valve;
`b2283f1e` later derived the 320-MB byte budget from it. The history is retained in
[`f4-resource-scaling.md` §14](f4-resource-scaling.md#14-where-20-000-000-came-from-and-what-still-crosses-it-490).

An elimination refusal reports the entry count when a row operation crossed its allowance. That
count is not the run's eventual peak. Raising a cap just above the crossing therefore does not
establish that the run would complete. Construction now reports exact demand before allocating
rows (#557); that demand still does not establish the subsequent elimination peak.

The fresh explicit-cap sweep confirms the issue's reduced-row peaks, measured with a generous
64-million reference allowance:

| Input | At 20 million | At 64 million | Completed batch peak |
|---|---|---|---:|
| Anemoi, GF(65537), N=5 FCICO | entry refusal | complete, 109 basis elements | 22,530,520 |
| Anemoi, GF(65537), N=6 PCICO | entry refusal | complete | 24,011,204 |
| random MQ, 10 variables | complete | complete | 3,933,045 |
| Anemoi, GF(65537), N=4 FCICO | complete | complete | 928,555 |
| Anemoi, GF(65537), N=4 PCICO | complete | complete | 158,757 |
| Anemoi, GF(65537), N=5 PCICO | complete | complete | 2,026,887 |
| Poseidon, full 80-variable rf4/rp2 system | entry refusal | entry refusal at 64,001,732 | **unknown** |
| Cyclic-9, GF(2147483647) | entry refusal | entry refusal at 64,000,470 | **unknown** |

The full-width Poseidon input is unsliced. A refusal is inconclusive; it is not a statement about
whether that system has a solution. Likewise, restoring an Anemoi basis computation is not a
verified field point or a cryptanalytic frontier extension. Raising the default to 32 million is
not claimed to complete Poseidon or Cyclic-9. Their eventual peaks remain unknown, and no larger
default is justified from the crossing counts alone.

## Protocol and scope

One process per row, one worker pinned to CPU 2 on `fedora` (Threadripper PRO 5995WX), release,
x86-64-v3, fat LTO, one codegen unit, `--no-default-features`. Builds completed before measurements, which were serialized
under `tools/benchlock.sh`. Each process had a 16-GiB virtual-address ceiling, a cooperative
600-second F4 budget and a 630-second external watchdog. The original sweep's entire watchdog was
1,800 seconds. The limits are experiment ceilings, not a prediction of workload cost.

The instrument separates the completed-batch peak, final-interreduction reporting when present,
process RSS and the refusal message. A stopped run's `completed_peak_live_entries` excludes the
failed batch and must not be presented as its full-run peak. Single runs are sufficient to pin
these deterministic entry counters; no timing speedup is inferred from the single-run cohorts.
Completed reduced-basis digests are compared across caps before drawing a budget conclusion.

[`research/live-entry-budget/README.md`](../../research/live-entry-budget/README.md) documents the
instrument, pinned generator source, input export and reproduction. The large regression's small
polynomial fixture is kept under `src/grobner/f4/test-data/`; its expected 109-element basis digest
comes from the completed 64-million reference run. A release-only CI invocation runs that test
explicitly, including a second pass proving that an explicit 20-million limit still refuses.

## New-default re-sweep

All 28 ordinary sweep records are retained in
[`runs.json`](../../research/live-entry-budget/runs.json). Across caps, every completed system has
one exact reduced-basis digest. Completed reduced-row peaks also agree exactly. The eleven-variable
Katsura control was measured at explicit 20-million and 64-million allowances as well as the new
default; all three return the same 537-element basis and the same 9,772,252-entry peak. Its input
matches the competitive corpus's arity, guarded by the example's automated test.

The following are the new-default rows. MB is decimal; raw JSON retains bytes. Refused rows'
last-completed-batch counts are deliberately omitted from this full-run peak column.

| Input | Default outcome | Completed batch peak | Final matrix-interreduction peak | Process peak RSS |
|---|---|---:|---:|---:|
| Anemoi N=4 FCICO | complete | 928,555 | 10,675 | 29.7 MB |
| Anemoi N=4 PCICO | complete | 158,757 | 1,443 | 7.9 MB |
| Anemoi N=5 FCICO | complete | 22,530,520 | 91,497 | 510.7 MB |
| Anemoi N=5 PCICO | complete | 2,026,887 | 15,901 | 55.5 MB |
| Anemoi N=6 PCICO | complete | 24,011,204 | 353,740 | 586.7 MB |
| random MQ, ten variables | complete | 3,933,045 | 68,367 | 139.5 MB |
| Katsura, eleven variables | complete | 9,772,252 | 383,733 | 330.4 MB |
| Poseidon, full rf4/rp2 system | entry refusal at 32,001,042 | unknown | not reached | 1,381.1 MB |
| Cyclic-9 | entry refusal at 32,001,349 | unknown | not reached | 886.7 MB |

No completed new-default final interreduction fell back. The RSS rows show why the payload allowance must not
be advertised as a process-memory ceiling.

The current echelon-row control for N=5 FCICO completes at an explicit 20-million cap, with
1,543,889 peak batch entries and the same 109-element reduced basis. Its 88,166 maximum batch rows
become 27,570 with reduced rows; batch entries instead rise to 22,530,520, reproducing #659's
14.59x exchange. The echelon control's final matrix attempt fell back to division; its batch peak
is reported separately. Corresponding process peaks are 456.4 MB for echelon and 510.7 MB for
reduced rows. The policy retains reduced rows and admits their measured cost.

## Supervised unbounded Poseidon attempt

The same full-width input was then run with row, column, entry and byte limits lifted, while
retaining the 600-second cooperative wall budget and external supervision. The kernel's soft and
hard virtual-address limit was verified at 17,179,869,184 bytes (16 GiB). An external watchdog
allowed 660 seconds plus termination grace.

The process aborted on allocation after **174.03 seconds**, at **16,164,347,904 bytes** measured
peak RSS (15.054 GiB). The refused allocation was 316,224 bytes. GNU time collected the measured
child high-water mark; it is neither the supervising Python process's memory nor an entry-derived
estimate. The source, base, patch id, verified address limit and raw failure are retained in
[`poseidon-unbounded.json`](../../research/live-entry-budget/poseidon-unbounded.json).

This is a **bounded negative result**, with process exit status 134/SIGABRT and no returned F4
report or basis digest. GNU time's `%x` text says zero for this signalled child; it must not
supersede the actual nonzero exit status and `Command terminated by signal 6`. The supervisor
returned successfully after recording the failed child, not after a completed basis computation.
The allocation site is not attributed by this run, and the full successful live-entry peak remains
unknown. In particular, this is not evidence that a particular larger entry cap would finish.

The earlier typed F4 refusals independently establish demand beyond 64 million entries. Together
with this externally bounded attempt, they retire the claim that the original Poseidon stop was
a tiny budget miss. The default policy therefore restores the measured Anemoi regression envelope
rather than pricing an uncharacterized full-width campaign into every library call.

A Linux reproduction, after exporting the input and building the example, is:

```sh
(
  ulimit -v 16777216
  ZEEBRA_MACHINE=fedora ZEEBRA_AFFINITY=2 ZEEBRA_WALL_SECONDS=600 \
    tools/benchlock.sh live-budget-unbounded \
    timeout --signal=INT --kill-after=10s 660 taskset -c 2 /usr/bin/time -v \
    /buildcache/cargo-target/zeebra-659/release/examples/f4_live_budget \
    /buildcache/cargo-target/zeebra-659/poseidon31-cico-t16-rf4-rp2.system \
    unbounded reduced
)
```

A resource-stopped invocation returns nonzero; retain its stderr and external RSS evidence rather
than inventing an F4 completion record. The address-space ceiling is distinct from a resident-set
ceiling. Retain external time and memory ceilings when lifting internal limits.

## The signature engine's charge (#1271)

The signature engine reads the same allowance in bytes (`SigF4Options::max_live_bytes`, set by
the dispatch from `F4Options`). Until #1271 each batch was charged everything its schedule
allocated: one workspace per worker, phase A's pre-reduced rows in addition to the final rows, and
the parallel cascade's coordination slots. That made the charge grow with the team. #1163's
confirmation read (ZF `3ac06442`, `research/1163-m35-confirmation/records/r-9.jsonl.gz`) shows
the result on Chandrasekhar-H 13 at 2⁶⁴ − 353: complete at one worker in 9 of 9 attempts, and at
16 workers the route was `Shipping(Fallback(TooManyLiveBytes { bytes: 512033501, limit:
512000000 }))` in 9 of 9. The `TooManyNonzeros` the caller saw came from the conventional F4 the
dispatch fell back to, and its count varied by attempt because that engine's workers cross the
limit concurrently.

A batch is now charged what one worker's serial cascade holds: its sparse rows and their lane
forms, the two pivot maps, one workspace, and each final row. Final rows are the same on every
schedule, so the charge and the refusal are the same at every worker count and on either cascade.
`claim_peak_live_bytes` reports that charge. What a team holds beyond it is reported as
`claim_peak_scratch_bytes` and is not bounded by the budget. This matches the definition above: a
live matrix entry, not process memory.

Two things this did not change. It left the limits at 32 million entries and 512 million bytes;
#1186 raised them, in the next section. And conventional F4's parallel forward keeps its own rule: a
reservation that does not fit sends the batch to the serial kernel, and a budget below the serial
peak refuses with the serial error (`a_tight_budget_falls_back_to_serial_admission`). The
signature engine does not degrade that way; it leaves the team's scratch uncharged instead, so a
large batch keeps its workers.

`claim_peak_live_bytes` figures recorded at more than one worker before this change include the
scratch and are not comparable with later ones. One-worker figures are unchanged.

## Raised for the limit-only rows (#1186)

### Decision

`F4Options::recommended()` and `default()` are **187,500,000 live entries and 3,000,000,000
bytes**, up from 32,000,000 and 512,000,000. `SigF4Options::default().max_live_bytes` follows, and
the dispatch hands the signature engine the same bytes. `baseline()` keeps 20,000,000 and
320,000,000. The matrix row and column limits are unchanged: 200,000 for conventional F4 and
2,000,000 for the signature engine.

The constants are fixed. They do not scale with the machine's memory or with the worker count, so
a typed refusal is the same on every host and the same rows complete on the bench host and on a
laptop. The owner's decision of 2026-11-29 on #1186 was to raise the default and to shrink the
footprint as well; the footprint half is #1240, and #1291, which has since merged.

**A raised limit is not an algorithmic gain.** Every completion below is a completion-frontier
fact: the row stopped on a default and now does not. The walls are single development-mode runs
beside other work and are not timings.

### Protocol

One fresh process per row, one run each, on `fedora` (Threadripper PRO 5995WX), release build
(thin LTO, 16 codegen units) with `research-sigf4`. Development mode: unreserved CPUs, with
another session's `bench-job` on reserved CCDs and builds running alongside. Each process had a
300 s cooperative wall, a 360 s external one, and `tools/rss-guard.sh` at 16 GiB.

- **What a row needs** was read at `4ab1027c` with the forced signature engine and every size
  limit lifted: `sig_f4_study --engine sigf4 --live-gib 48 --matrix-side 20000000
  --interreduction-live-gib 48 --digest-only`. The charge is `claim_peak_live_bytes`, the figure
  the budget is compared with. `sig_f4_study` leaves the 31-bit lane off; where the shipping lane
  changes the charge at 2³¹ − 1, the second figure is `m34_matrix --engine sig`'s.
- **The confirmation** was read at `458eac10` (`measured/1186-limits`) with shipping `Adaptive`
  and no research flag: `m34_matrix --engine adaptive --workers 1|16`. Peak RSS is
  `call_peak_rss_bytes`, the process high-water mark at the end of the library call, before the
  harness renders the basis for its digest (#1294).
- Digests are `reduced-basis-v1`, compared with grobx 0.155.1's recorded digest where the
  repository holds one (`research/1162-m35-baseline`, `research/1080-m35-hilbert`,
  `research/m34-public-corpus`, `research/m34-structural-corpus`). The M36 panel's grobx records
  carry `basis_m33` instead, which `sig_f4_study` reports: Noon-11 at three fields and
  `mq-full-13-s0` at 2³¹ − 1 agree with them.
- The M36 panel's untouched rows were not read: every row at 2⁶⁴ − 353, and Eco-14 and
  Chandrasekhar-H 14 at 2⁶⁴ − 59. Their Goldilocks rows stand in. Every row read at more than one
  64-bit field has the same charge, matrix sides and entry counts at each.

### What each row needs

| Row | Largest batch's charge | Rows × columns | Interreduction peak entries | Wall | Peak RSS |
|---|---:|---:|---:|---:|---:|
| `mq-random-11-s11@m31` | 583 MB | 326,469 × 328,138 | 2.5 M | 23.5 s | 0.80 GiB |
| `mq-random-12-s12@m31` | 1,113 MB | 412,358 × 413,809 | 1.8 M | 24.7 s | 1.30 GiB |
| Eco-14 @ Goldilocks, 2³¹ − 1 | 652 MB (lane: 343 MB) | 47,911 × 52,153 | 7.7 M | 105 s, 91 s | 1.77, 1.63 GiB |
| `mq-full-13-s0` @ 2⁶⁴ − 59, Goldilocks, 2³¹ − 1; `mq-full-13-s1` @ Goldilocks | 674 MB | 7,067 × 14,594 | 18.0 M | 149–190 s | 2.75–2.99 GiB |
| `zb-ps-8-8-d3-t10-s1` @ 2³¹ − 1, 2⁶⁴ − 59 | 1,650 MB (lane: 902 MB) | 178,708 × 184,932 | 22.3 M | 127 s, 154 s | 1.97 GiB |
| Chandrasekhar-H 14 @ Goldilocks, 2³¹ − 1 | 1,520 MB | 43,603 × 57,995 | 41.1 M | 155 s, 136 s | 6.15, 5.69 GiB |
| Dense MQ14: `mq-full-14-s0`, and `zb-pd-14-14-d2-s1`, which has the same shapes | **2,318 MB** at Goldilocks, 16 workers (`m34_matrix --engine sig --live-budget-mb 3000`); lane, one worker: 1,164 MB | 12,682 × 27,023 | not read | 196 s at 16 workers; not finished in 300 s at one worker | 8.69 GiB |
| Noon-10 @ 2³¹ − 1 (admitted since #1219) | 319 MB | 526,074 × 563,373 | 17.4 M | 10.7 s | 1.73 GiB |
| Noon-11 @ 2⁶⁴ − 59, Goldilocks, 2³¹ − 1 | 2,069 MB | 2,489,941 × 2,599,003 | 109.9 M | 106–109 s | 11.8–12.8 GiB |
| `sd-fee-2@p31`, forced | 647 MB | 596,889 × 600,814 | 0.2 M | 28.1 s | 0.80 GiB |
| GF(2) MQ n = 14 (`m34_matrix --engine sig --research-envelope`) | not finished: 1,649 MB reached | 2,986,084 × 2,990,581 reached | — | stopped at 300 s | 3.66 GiB |
| `mq-dense-20-s20@m31` | not finished in 360 s without the lane; see the confirmation | | | | |

Dense MQ14 is the largest charge among the rows that complete inside the 16 GiB guard. 3 GB is
the smallest round byte value at least 20% above it (29%), and 187.5 million entries is the same
3 GB over a 16-byte entry, so the two limits stay coupled. The first candidate, 2 GB (`ac7e9023`),
was above every other row and split this one: admitted at one worker at 2³¹ − 1, where the lane's
form is charged 1,164 MB, and refused at 16 workers
(`TooManyLiveBytes { bytes: 2109702200, limit: 2000000000 }`) and over 64-bit fields. That the
charge can depend on the team over a 31-bit prime is #1384.

### Confirmation at the default

Shipping `Adaptive`, no research flag, `458eac10`. Every completion is on the signature route.
"= grobx" means the digest equals grobx's recorded one; a bare digest has no recorded reference in
the `reduced-basis-v1` format, and it is the same at 1 and 16 workers.

| Row | 1 worker | Wall | Peak RSS (GiB) | 16 workers | Wall | Peak RSS (GiB) | Team | Digest |
|---|---|---:|---:|---|---:|---:|---:|---|
| `mq-random-11-s11@m31` | complete | 19 s | 0.81 | complete | 12 s | 0.80 | 16 | `d601b01fd643` = grobx |
| `mq-random-12-s12@m31` | complete | 19 s | 1.31 | complete | 15 s | 1.30 | 16 | `0deb02acc361` = grobx |
| `noon-10@m31` | complete | 11 s | 1.41 | complete | 11 s | 1.47 | 16 | `10a120ebc28f` = grobx |
| `sd-fee-2@p31` | `TooManyRows` | 6 s | 0.29 | `TooManyRows` | 3 s | 0.28 | 16 | — |
| `sd-fee-2@p64` | `TooManyRows` | 7 s | 0.29 | `TooManyRows` | 3 s | 0.28 | 16 | — |
| `eco-14@m31` | complete | 63 s | 1.55 | complete | 38 s | 1.67 | 16 | `fe95659f92d2` |
| `eco-14@goldilocks` | complete | 106 s | 1.63 | complete | 63 s | 1.76 | 16 | `8c54ba0d9bba` |
| `mq-full-13-s0@m31` | complete | 52 s | 2.19 | complete | 21 s | 2.19 | 16 | `86da44f35f65` |
| `mq-full-13-s1@goldilocks` | complete | 193 s | 2.18 | complete | 32 s | 2.19 | 16 | `a57da5deace0` = grobx |
| `mq-full-13-s0@goldilocks` | complete | 194 s | 2.18 | complete | 32 s | 2.19 | 16 | `2dc00d9b829a` |
| `mq-full-13-s0@w59` (2⁶⁴ − 59) | complete | 181 s | 2.18 | complete | 28 s | 2.19 | 16 | `b4860f777853` |
| `zb-ps-8-8-d3-t10-s1@p31` | complete | 88 s | 1.97 | complete | 48 s | 1.97 | 8 | `0147b9945e45` = grobx |
| `zb-ps-8-8-d3-t10-s1@p64` | complete | 152 s | 1.97 | complete | 69 s | 1.97 | 8 | `17f38461666f` = grobx |
| `gen-chandrasekhar-h-14@m31` | complete | 92 s | 4.38 | complete | 60 s | 4.85 | 16 | `28c3cda7d235` |
| `gen-chandrasekhar-h-14@goldilocks` | complete | 144 s | 4.41 | complete | 64 s | 4.84 | 16 | `6b724df7f1df` |
| `mq-dense-20-s20@m31` | complete | 181 s | 2.11 | complete | 26 s | 2.40 | 16 | `0446f6014289` = grobx |
| `zb-pd-14-14-d2-s1@p31` | complete | 298 s | 8.68 | complete | 110 s | 8.69 | 16 | `a8f20d3ffb43` = grobx |
| `mq-full-14-s0@m31` | complete | 299 s | 8.68 | complete | 110 s | 8.69 | 16 | `a9298cc59dc6` |
| `mq-full-14-s0@goldilocks` | no record (external 360 s cap) | — | — | complete | 182 s | 8.69 | 16 | `9a9e03801a19` |
| `mq-full-14-s0@w59` (2⁶⁴ − 59) | no record (external 360 s cap) | — | — | complete | 179 s | 8.69 | 16 | `e80d0081d1a8` |
| `noon-11@m31` | signature `TooManyRows` at 2,000,000, then `TooManyRows` | 101 s | 8.64 | signature `TooManyRows` at 2,000,000, then `TooManyRows` | 102 s | 9.12 | 16 | — |
| `noon-11@goldilocks` | signature `TooManyRows` at 2,000,000, then `TooManyRows` | 101 s | 8.63 | signature `TooManyRows` at 2,000,000, then `TooManyRows` | 98 s | 9.13 | 16 | — |
| `mq-random-14-s14@gf2` | signature `TooManyRows` at 2,000,000, then `TooManyRows` | 293 s | 2.93 | signature `TooManyRows` at 2,000,000, then `TooManyRows` | 215 s | 3.03 | 16 | — |

**The worst admitted peak is 8.69 GiB**, dense MQ14 at 16 workers, 54% of the 16 GiB guard. Its
process peak with the harness's digest text is 11.1 GiB.

`rss-guard.sh` exited 2 (a failed `/proc` read) instead of 0 on one of these attempts, Eco-14 at
Goldilocks with 16 workers. The table holds the harness's own reading, which is far from the
ceiling.

### Still refused

- **Noon-11** (three fields). It needs 2.49 M signature rows against the 2,000,000 limit, and its
  resident size passes 16 GiB with the limits lifted (17.1 GiB at one worker and 17.6 GiB at 16
  through `m34_matrix`; the guard ended both). It is a footprint row (#1240), not a limit row.
- **GF(2) MQ n = 14.** Not limit-only at this wall. With the limits lifted neither engine finishes
  in 300 s: the signature engine had reached 2,986,084 rows at degree 12 at one worker and crossed
  a 3,000,000-row limit at 16, and conventional F4 crossed the entry allowance.
- **`sd-fee-2`** (both primes). It has five variables, so the dispatch never tries the signature
  engine, and conventional F4 stops on its own 200,000-row limit. It is limit-only on that limit:
  with `--matrix-side 20000000` F4 completes in 20.2 s at 495,144 × 499,037, 27.3 M peak entries
  and 0.64 GiB, digest equal to grobx's. The row limits are #1386's question, because the
  dispatch scales F4's limit ×10 for the signature engine and that would admit Noon-11.
- **Dense MQ14 at one worker over a 64-bit field** is admitted and does not finish. The two
  300 s attempts were ended by the external cap, and `mq-full-14-s0@goldilocks` under a 1,200 s
  wall stopped on it at signature degree 14 with 6.67 GiB resident. It completes at 16 workers
  (179–182 s) and at one worker over 2³¹ − 1 (298–299 s, at the edge of the 300 s wall), where
  the lane applies.

### What the raise costs

- **A refusal comes later and holds more.** Noon-11 at 2³¹ − 1 was refused at 18 s and 2.08 GiB
  at 512 MB (`--live-budget-mb 512`); it now runs about 100 s and reaches 8.6–9.1 GiB before its
  two stops, and GF(2) n = 14 runs 215–293 s and reaches 3.0 GiB. Under a 300 s wall Cyclic-9
  at 2³¹ − 1, which the dispatch sends to conventional F4, was refused at 52 s and 1.11 GiB at 512 MB
  (`--live-budget-mb 512`) and now runs to the wall, at 76.6 M entries and 2.94 GiB.
- **Cyclic-9 at 2³¹ − 1 is admitted, which nobody asked for.** Under an 1,800 s wall conventional
  F4 completes it at one worker in 709 s with 131,011,215 peak entries (70% of the allowance) and
  4.67 GiB, and shipping `Adaptive` (route `Shipping(DegreeSpread)`) at 16 workers in 130 s with
  133,294,536 entries and 5.02 GiB; 1,344 elements and the same digest, `f3a3aac497a4`, with no
  external reference. The earlier sections record its peak as unknown past 64 million entries.
  The 16-worker read is on the rebased tree (`093936d6`). The full-width Poseidon system of the
  earlier sections was not re-read: its unbounded run reached 15 GiB, so where the present
  default stops it is not known.
- **Chandrasekhar-H 14 now completes.** At the measured commit the signature engine's final
  interreduction still read `F4Options::default()` and not the run's limits (#1291); the
  default's allowance is now 187.5 M entries and the closure is 41.1 M, so the stage was admitted.
  #1291 was fixed on `main` (`85930476`) after these reads: the stage now takes the run's limits,
  which at the defaults is the same 187.5 M entries. On the rebased tree
  (`093936d6`) seven rows were read again and agree with the table: Chandrasekhar-H 14 at
  Goldilocks (1 and 16 workers) and 2³¹ − 1 (16), `mq-random-12-s12` (16), Eco-14 at 2³¹ − 1 (1),
  `mq-full-13-s0` at Goldilocks (16), each complete on the signature route with the same digest
  and resident size, and Noon-11 at 2³¹ − 1 (16), with the same two stops.
- **The charge depends on the team over a 31-bit prime** (#1384), so the headroom above is 29%
  over a 64-bit field and is not one number at 2³¹ − 1.

### Tests

`test_recommended_live_budget_admits_the_limit_only_rows` pins the constants and the headroom.
`test_default_live_budget_reaches_the_signature_engine` pins the propagation.
`test_default_live_budget_admits_a_limit_only_row_scaled_down` runs Katsura-7 under budgets in the
proportion 512 MB and the default bear to `mq-random-12-s12`'s charge: refused at the first,
complete on the signature route at the second.

## Reading historical records

Prior published figures retain their original policies. Reproduce a pre-change recommended
20-million-entry policy with `F4Options::recommended().with_live_entries::<F>(20_000_000)` plus
the record's strategy settings. `baseline()` also retains its old budget but deliberately selects
different strategies, so it is not a substitute for a historical recommended configuration.

The older Anemoi basis timings and pre-#575 echelon-row counts remain historical measurements;
they are not silently re-attributed to today's reduced-row strategy or larger default. The new
policy restores the reported completion without reverting #575's reduction strategy. Existing
competitive history is retained rather than repriced or overwritten; new measurements carry the
actual allowance in `environment.policy`. No comparison should pool different policies as one
configuration.
