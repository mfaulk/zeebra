# Monomial-table probes re-taken on M38's `main`: counts, prefetch behind a switch (#1410)

**Verdict:** rejected. No prefetch arm moved the call by more than 1.5% against the note's own bar of 3%, and the 16-worker pinned test was never taken. `SignatureTuning::table_prefetch` was removed in M45 (#2277, [`m45-a-baseline.md`](m45-a-baseline.md) §3); `507cd063` is a commit on `main` that still carries it.

**Status:** laptop stage, 2026-12-03. A direction, not a result. The 16-worker accept read and the
x86 miss counters belong to the bench host (§6). **Laptop verdict: no-go for the 3% bar. The
lookup is still a meaningful share, but no prefetch arm moves the whole call by more than 1.5%.**
**Measured at:** `7d430500` (`main` at `e1afad9d` plus `SigF4Options::table_prefetch`; binary
sha256 prefix `0944eefd4e314279`). `m34_matrix` built with `--release --features research-sigf4`
and `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16` (the shipped profile
is fat LTO) by rustc 1.95.0. The study binary is that commit plus
[`probes.patch`](../../research/1410-m38-table-probes/probes.patch), built with
`--features research-sigf4-probes`. **Development mode:** Apple M4 Pro laptop (aarch64, 10
performance and 4 efficiency cores), macOS, unpinned, no reservation, shared with four other
agents' builds. One-minute load average 4.4 to 10.4 across the A/B runs. Peak RSS is not recorded.
**Data:** [`research/1410-m38-table-probes/`](../../research/1410-m38-table-probes/README.md).
**Earlier study:** [`monomial-table-probes.md`](monomial-table-probes.md) (#1454, at `88551677`,
before id-backed terms became the default in #1240).
**Plan:** [`MILESTONE-SPARSE-LANE.md`](../MILESTONE-SPARSE-LANE.md) §4, package N; tracker #1565.

## 1. Summary

| Question | Answer |
|---|---|
| Is the lookup still a meaningful share on `main`? | **Yes.** The lookup's symbols are 5.7 to 6.0% of one-worker samples (7.2 to 7.7% without the harness digest). The serial symbolic stage is 10 to 17% of the call at one worker and 21 to 43% at 14 (§3) |
| Probes and compares per lookup | Unchanged from #1454: 1.07 to 1.17 slots and 1.0 entry compares per lookup, with no false tag match. There are 6 to 8% fewer lookups (§2) |
| What id-backed terms changed | Every lookup now first reads its **source** term's entry for the monomial and hash, so the chain is three dependent reads: source entry, then home slot, then found entry. In a 128 KiB table-only model the source read misses 0.70 to 0.97 times per lookup. The found entry now misses half as often as in #1454. At 512 KiB the model's misses per lookup double on MQ-12 and Chandrasekhar-12 (§2) |
| The switch | `SigF4Options::table_prefetch` (`TablePrefetch::Off` by default). `Rolling(d)` hints term `k + d`'s home slot, and term `k + 2d`'s source entry, which that slot's hash needs. `Batched` hints sixteen entries, then sixteen slots, then interns the sixteen. Every id, batch, work counter and basis is unchanged (§4) |
| Laptop A/B | `rolling:8` and `rolling:16` cut the symbolic stage to 0.95 to 0.995x but the call only to 0.985 to 1.008x, and CPU time to 0.986 to 1.008x. `batched` slows the stage on Katsura-12 and MQ-12. No arm reaches 3% on any row at 1 or 14 workers (§5) |
| (b), a 32-byte entry | Counted, not built. The largest exponent is 12 to 14 on all three rows, so **every** entry (12,319, 12,845 and 22,788) would fit `u8` exponents in 32 bytes, or even 4-bit fields. In the model this cuts 512 KiB misses per lookup from 0.34 to 0.010 on MQ-12 and from 0.27 to 0.10 on Chandrasekhar-12 (§2) |

## 2. The re-count

One solve per row at one worker, `--engine sig`, switch off, from [`probes.sh`](../../research/1410-m38-table-probes/probes.sh). The instrument is #1454's (slots read, entry compares, a table-only LRU model at 128 KiB, 512 KiB and 16 MiB), plus one new kind of read, `source`: the entry that `MonomialTable::intern_times` reads for the source term's monomial and hash. The symbolic stage is serial, so these counts do not depend on the worker count.

| Row | Lookups (#1454) | Slots per lookup (#1454) | Compares per lookup (#1454) | False compares | Already in batch | Source reads per lookup | Entries | Table KiB | Max exponent |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Katsura-12 | 23.9 M (25.4 M) | 1.087 (1.085) | 0.9995 (0.9995) | 0 | 0.9978 | 1.000 | 12,319 | 1,026 | 12 |
| MQ-12 | 64.2 M (69.1 M) | 1.173 (1.169) | 0.9998 (0.9998) | 0 | 0.9991 | 1.000 | 12,845 | 1,059 | 13 |
| Chandrasekhar-12 | 40.8 M (44.1 M) | 1.069 (1.067) | 0.9994 (0.9995) | 0 | 0.9973 | 1.000 | 22,788 | 1,936 | 14 |

The hit rate is 0.9994 to 0.9998. Entries are 64 bytes (`Monomial<12>`), the load factor is 0.35 to 0.39, and the table sizes are #1454's.

Table-only model, misses per lookup. "Without source" is #1454's definition (home, next, compare, insert, stamp); "with" adds the new source read.

| Row | Cache | Home miss (#1454) | Compare miss (#1454) | Source miss | Misses without source (#1454) | With source |
|---|---|---:|---:|---:|---:|---:|
| Katsura-12 | 128 KiB | 0.655 (0.562) | 0.325 (0.693) | 0.695 | 1.003 (1.259) | 1.698 |
| Katsura-12 | 512 KiB | 0.005 (0.003) | 0.007 (0.006) | 0.003 | 0.012 (0.009) | 0.015 |
| MQ-12 | 128 KiB | 0.828 (0.772) | 0.475 (0.957) | 0.967 | 1.395 (1.747) | 2.362 |
| MQ-12 | 512 KiB | 0.100 (0.044) | 0.065 (0.113) | 0.169 | 0.169 (0.158) | 0.338 |
| Chandrasekhar-12 | 128 KiB | 0.699 (0.650) | 0.309 (0.711) | 0.714 | 1.055 (1.367) | 1.769 |
| Chandrasekhar-12 | 512 KiB | 0.103 (0.067) | 0.067 (0.104) | 0.095 | 0.172 (0.172) | 0.267 |

With 32-byte entries modelled, misses per lookup with the source read included are 0.97, 1.42 and 1.29 at 128 KiB, and 0.001, 0.010 and 0.098 at 512 KiB. At 16 MiB every row misses only on inserts. The full tables are in [`tables.md`](../../research/1410-m38-table-probes/tables.md).

So id-backed terms moved the miss rather than removing it. The found entry is now often a line the
source read or a neighbour has just brought in, so its misses halved. The source entry is a new
miss of about the same size, and it sits at the head of the dependent chain. At the bench host's
512 KiB L2 the model's misses per lookup are 0.27 to 0.34 on MQ-12 and Chandrasekhar-12, twice
#1454's 0.16 to 0.17. If anything this makes the x86 counters (§6) more worth taking than they were.

## 3. Share

macOS `sample` at 1 ms, one worker, switch off, whole process ([`samples/`](../../research/1410-m38-table-probes/samples/), by [`samples.py`](../../research/1410-m38-table-probes/samples.py)):

| Row | `find_or_insert` | `local` | `View::intern_times` | Lookup together | Without the harness digest | `Monomial` product |
|---|---:|---:|---:|---:|---:|---:|
| Katsura-12 | 3.1% | 2.0% | 0.6% | 5.7% | 7.4% | 0.8% |
| MQ-12 | 3.7% | 1.7% | 0.5% | 5.9% | 7.2% | 0.9% |
| Chandrasekhar-12 | 3.1% | 2.0% | 0.9% | 6.0% | 7.7% | 1.8% |

#1454 had `find_or_insert` alone at 3.7 to 4.7%. These figures agree with #1569's attribution
(`m38-n-symbolic.md` §2: `find_or_insert` 48 to 56% of the symbolic stage).

Here is the stage's share of the engine call, from `--stages` medians of the A/B's `off` arm (§5):

| Row | Stage at 1 worker | Of the call | Stage at 14 | Of the call |
|---|---:|---:|---:|---:|
| Katsura-12 | 174 ms | 16.7% | 172 ms | 43.0% |
| MQ-12 | 459 ms | 9.9% | 470 ms | 22.8% |
| Chandrasekhar-12 | 316 ms | 14.1% | 314 ms | 21.3% |

The stage is serial, so its share grows with the team: at 14 workers it is a fifth to two fifths
of the call. That is why the issue's bar is set at 16 workers. The lookup is not too small to
study on `main`, and this note does not stop at the re-count.

## 4. The switch

`SigF4Options::table_prefetch: TablePrefetch` (`src/grobner/sigf4/mod.rs`). It is wired as #1569's
`packed_keys` is: the option reaches `MonomialTable` (`table.rs`) at construction, and
`View::intern_times` (`engine.rs`) reads `table.prefetch_mode()` once per row. `m34_matrix` takes
`--table-prefetch off|rolling:D|batched` on the `sig` arm. It is not wired to the dispatcher's
signature route.

- **Hints only.** `prfm pldl1keep` on aarch64, `_mm_prefetch(T0)` on x86-64, and nothing
  elsewhere. A hint reads no memory and faults on no address, so ids, first-occurrence order and
  every batch are unchanged.
- **`Rolling(d)`.** Under id-backed terms, a term's home slot depends on its source entry's hash.
  So the loop hints term `k + 2d`'s entry and reads term `k + d`'s hash, which was hinted `d` terms
  earlier, to hint its slot. Under full terms (input rows, or `id_terms: false`) the hashes are
  already in an array, and only the slot is hinted. #1454's `rolling.patch` was this second form
  only.
- **`Batched`.** Sixteen terms at a time: hint the entries, then the slots, then intern. There is
  no product buffer. #1454 found that its 16-product stack buffer cost 4 to 15% by itself.
- **Packed keys.** While the table holds #1569's packed keys, the mode reads `Off`: packed lookups
  read no hashed slot.
- **Not tried:** a hint of the found entry. #1454's `both` arms cost 1 to 3%.

**Tests.** `sigf4::tests::test_table_prefetch_keeps_the_batches_counters_and_basis` runs four
arms (`Rolling(1)`, `Rolling(8)`, `Rolling(64)`, `Batched`) against `Off`. The systems are
Katsura-7 and Eco-8 over Mersenne-31, serially, under the 4-worker claim cascade and under full
terms, plus dense quadratics in six variables, Noon-5 over Goldilocks and Katsura-6 over a 64-bit
prime. Each run must give the same queued pairs, the same batches term for term, 21 work counters
(including `signature_metadata_bytes`) and the same basis, and the arm must have issued hints. In
the A/B every arm's digest and every non-time counter `m34_matrix` reports matched `off`'s on all
120 runs (§5).

## 5. Laptop A/B

One binary, four arms (`off`, `rolling:8`, `rolling:16`, `batched`), each solve a fresh process,
`--engine sig --stages`. The arm order rotates by repetition, and there are 5 repetitions at 1
worker and 5 at 14. CPU is user plus system seconds of the whole process from `/usr/bin/time -p`.
Ratios are arm ÷ `off`, paired by repetition: medians, with the range in brackets.
[`ab.sh`](../../research/1410-m38-table-probes/ab.sh), [`summarize.py`](../../research/1410-m38-table-probes/summarize.py).

| Row | Workers | Arm | CPU ratio | Call ratio | Symbolic ratio |
|---|--:|---|---|---|---|
| Katsura-12 | 1 | rolling:8 | 1.000 [0.952, 1.020] | 1.005 [0.946, 1.028] | 0.981 [0.955, 0.989] |
| Katsura-12 | 1 | rolling:16 | 1.000 [0.982, 1.020] | 1.003 [0.982, 1.023] | 0.982 [0.967, 0.993] |
| Katsura-12 | 1 | batched | 1.006 [0.964, 1.040] | 1.014 [0.955, 1.040] | 1.015 [0.993, 1.018] |
| Katsura-12 | 14 | rolling:8 | 0.986 [0.986, 1.019] | 0.995 [0.978, 1.020] | 0.985 [0.981, 0.992] |
| Katsura-12 | 14 | rolling:16 | 0.995 [0.991, 1.019] | 0.999 [0.996, 1.006] | 0.995 [0.988, 0.999] |
| Katsura-12 | 14 | batched | 1.000 [0.995, 1.009] | 1.015 [0.991, 1.022] | 1.017 [1.009, 1.022] |
| MQ-12 | 1 | rolling:8 | 1.003 [0.984, 1.029] | 0.999 [0.990, 1.036] | 0.983 [0.972, 0.989] |
| MQ-12 | 1 | rolling:16 | 1.008 [0.973, 1.015] | 1.008 [0.977, 1.017] | 0.994 [0.971, 0.996] |
| MQ-12 | 1 | batched | 1.007 [1.000, 1.028] | 1.003 [1.000, 1.022] | 1.028 [1.017, 1.036] |
| MQ-12 | 14 | rolling:8 | 0.995 [0.989, 1.011] | 0.999 [0.982, 1.006] | 0.997 [0.934, 1.032] |
| MQ-12 | 14 | rolling:16 | 0.999 [0.978, 1.011] | 0.997 [0.992, 1.011] | 0.977 [0.958, 1.039] |
| MQ-12 | 14 | batched | 1.004 [0.994, 1.014] | 1.017 [0.990, 1.021] | 1.043 [0.971, 1.072] |
| Chandrasekhar-12 | 1 | rolling:8 | 1.000 [0.985, 1.031] | 0.997 [0.982, 1.035] | 0.953 [0.928, 1.049] |
| Chandrasekhar-12 | 1 | rolling:16 | 0.997 [0.982, 1.012] | 0.997 [0.980, 1.019] | 0.952 [0.937, 0.984] |
| Chandrasekhar-12 | 1 | batched | 1.000 [0.994, 1.012] | 1.004 [0.994, 1.017] | 0.987 [0.972, 1.003] |
| Chandrasekhar-12 | 14 | rolling:8 | 1.000 [0.963, 1.043] | 0.988 [0.977, 0.999] | 0.949 [0.948, 0.973] |
| Chandrasekhar-12 | 14 | rolling:16 | 0.993 [0.963, 1.043] | 0.985 [0.977, 0.995] | 0.954 [0.947, 0.967] |
| Chandrasekhar-12 | 14 | batched | 0.994 [0.985, 1.031] | 0.995 [0.991, 0.997] | 0.979 [0.969, 0.986] |

The `off` medians are CPU 1.53, 6.17 and 3.24 s and call 1.044, 4.636 and 2.237 s at one worker;
CPU 2.14, 8.01 and 5.37 s and call 0.400, 2.060 and 1.477 s at 14.

**Reading.**

- **Rolling prefetch shortens the stage it targets, a little.** On Chandrasekhar-12 the stage reads
  0.95x at both worker counts, and every repetition at 14 workers is below 1. On Katsura-12 and
  MQ-12 it reads 0.98 to 0.995x. #1454's rolling arms did not move the stage measurably. Hinting
  the source entry is the new part, and it is the read that id-backed terms added.
- **The call barely follows.** A 5% cut of a stage that is 14 to 21% of the call is 0.7 to 1%, and
  that is what Chandrasekhar-12 shows: a 0.985 to 0.997x call. On Katsura-12 and MQ-12 the call
  ratio is within ±1.5%, which is the spread the arms show against each other. CPU time agrees: no
  arm's median is below 0.986.
- **Batched loses on the stage** on Katsura-12 and MQ-12 (1.015 to 1.043x), as #1454's batch did,
  even without the product buffer. Reading every entry twice, first to hint the slot and then to
  intern, costs more than the hints save.
- **Against the bar.** The issue asks for at least 3% on the whole solve at 16 workers, on two of
  the three rows. The best row here, at 14 workers, is 1.5%. On the laptop that misses. It would
  pass on the bench host only if a Zen 3 core's stage gained four to six times what the M4's does,
  for example because its 512 KiB L2 does not hold the table (§2).

## 6. What is left for the bench host

Both items are bench-host work under a reservation (`docs/guide/benchmarking.md`). Neither was
attempted here.

**1. The 16-worker accept read.** One binary, with `off` against the two rolling arms. `batched`
is dropped on this note's evidence.

```sh
git checkout <PR head>
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1410 RUSTC_WRAPPER=""
cargo build --release --features research-sigf4 --example m34_matrix --example m33_qualify
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build \
  --qualify "$CARGO_TARGET_DIR"/release/examples/m33_qualify --out catalog.json
git diff --exit-code research/1424-m37-panel/catalog-digests.json
cp "$CARGO_TARGET_DIR"/release/examples/m34_matrix m34_switch
R=research/1410-m38-table-probes
ROWS="katsura-12@m31 mq-full-12-s0@m31 gen-chandrasekhar-h-12@m31"
tools/bench-reserve.sh reserve
tools/bench-reserve.sh run 1410 16 $R/ab.sh ./m34_switch catalog.json ab-w16.jsonl 16 9 \
  off,rolling:8,rolling:16 $ROWS
tools/bench-reserve.sh run 1410 8 $R/ab.sh ./m34_switch catalog.json ab-w1.jsonl 1 9 \
  off,rolling:8,rolling:16 $ROWS
tools/bench-reserve.sh release
python3 $R/summarize.py ab-w16.jsonl ab-w1.jsonl
```

To accept: at 16 workers, the call ratio is at most 0.970 on two of the three rows and above 1.02
on none, and `summarize.py` exits 0 (digests and counters identical). Read the `Call ratio` column;
on Linux, `ab.sh`'s CPU column is the whole process, like the laptop's.

**2. Real L1 and L2 misses** on the table, to replace the model's lower bound. Use one worker, the
`off` arm, and the same binary built with frame pointers off, as shipped. `intern_times` and
`local` inline into `View::intern_times`, so attribute by the `MonomialTable` and `View` symbols
together:

```sh
for id in $ROWS; do
  tools/bench-reserve.sh run 1410 1 perf record -e L1-dcache-load-misses,l2_cache_req_stat.ic_dc_miss_in_l2 \
    -c 2000 -o perf-$id.data -- ./m34_switch --catalog catalog.json --id $id --engine sig \
    --workers 1 --table-prefetch off
  perf report -i perf-$id.data --sort symbol --stdio | grep -E 'MonomialTable|View.*intern_times|Overhead|^# Samples'
  tools/bench-reserve.sh run 1410 1 perf stat -e cycles,instructions,L1-dcache-load-misses,l2_cache_req_stat.ic_dc_miss_in_l2 \
    -- ./m34_switch --catalog catalog.json --id $id --engine sig --workers 1 --table-prefetch rolling:16
done
```

Divide the table symbols' misses by §2's lookups. Then compare them with the model's 512 KiB row:
0.015, 0.338 and 0.267 misses per lookup. If the L2 misses come in well above the model, (b), the
32-byte entry, is the lever. §2 counts that every entry on these rows fits it. If they come in near
the model, the table is not where the 16-worker time goes, and #1410 can close as a reject.

## 7. Limits

- One machine, shared and unpinned. Load averages were 4.4 to 10.4. This is a direction only.
- 14 workers, not 16, and an M4, not a Zen 3. The M4 Pro's 16 MiB L2 per cluster holds the whole
  table, and a Zen 3 core's 512 KiB L2 does not.
- The model sees only the table's own lines, so its miss rates are a lower bound.
- The `sig` arm only; the dispatcher's route does not see the switch.
- Not combined with `packed_keys` (#1569), which bypasses the hashed slots that the switch hints.
  If packed keys are adopted, the hint to re-try is the packed slot of term `k + d`, computed from
  the compact `keys` array.
