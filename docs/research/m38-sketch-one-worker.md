# The sketch zero test on `main`, one worker only (#1496, laptop stage)

**Verdict:** rejected as a default: `sketch_zeros` stays opt-in, by citation and with no M45 read ([`m45-a-baseline.md`](m45-a-baseline.md) §5; final table in [`m45-s-combined.md`](m45-s-combined.md) §5): it changes the guarantee, so it cannot be an exact default. When written: The one-worker sketch port is opt-in pending the pinned timing gate.

**Status:** M38 nice-to-have (#1565), the laptop stage of #1496 after the owner's decision of
2026-12-02, 2026-12-03. **The tagged sketch code is on a branch over current `main`, one worker only,
and its counts reproduce the tag's exactly. On nine rows declared before they were run, the gate
never cost products and kept most of what an ungated sketch saves where there was anything to
save. The pinned timing gate is the bench host's (§6).**

**Measured at:** `00ab6e43`, the port of tag `measured/1496-lane-sketch` (`f4945b99`) onto `main` at
`e1afad9d`. Later commits on the branch touch only `research/1496-sketch-one-worker/` and this note.
`examples/m34_matrix.rs` built with `--release --features research-sigf4,m34-narrow-shapes` (Thin
LTO, 16 codegen units), rustc 1.95.0, aarch64-apple-darwin.

**Mode:** deterministic counts, one worker, fresh process an attempt, unpinned, on an Apple M4 Pro
laptop with other agents building. `call_ns` is one exact attempt against the median of the sketch
attempts, **a prior only**. The harness reads no process peak on macOS.

**Records:** [`research/1496-sketch-one-worker/`](../../research/1496-sketch-one-worker/README.md).
**Follows:** [`m37-sketch-lane-kernel.md`](m37-sketch-lane-kernel.md), whose §5 the owner settled.

## 1. Findings

1. **The port is faithful.** On the five original rows at 2^31 − 1 and 2^64 − 59, seeds 1 to 3,
   every sketch run rules the same rows in the same number of batches as at the tag, and saves the
   same share of products (§3).
2. **Every digest, batch count and zero-row count equals the exact engine's**, in all 66 sketch
   runs: 30 on the original rows, 36 on the untuned rows (the default gate and the ungated arm).
3. **The gate carries to sizes it was not shaped on.** Chandrasekhar-H 11 and 13 and dense MQ 13
   save 40–71% of the exact arm's products, 2–11 points short of an ungated sketch.
4. **It does not lose on families it never saw.** Of the six public-corpus systems, five are small
   (under 4 M products) and one, Hairer-2, has 751 M. Ungated, the sketch would cost Hairer-2 22–45%
   more products. The gate sketched none of its batches. Nowhere did the gate spend more than it
   saved.
5. **What the gate gave up** is Signal-theory F744, 1.8 M products, where an ungated sketch saves
   22% and 41% and the gate opens no batch. Its exact run takes about 10 ms.

## 2. The port

The tag's code applied over `main` with one conflict in substance:

- **#1415's shared reducer rows.** A batch reduced in the field, not the lane, keeps its reducers as
  columns and shared coefficients, and the field rows are empty. The tag's kernel indexed the field
  rows and panicked there. The kernel now reads that form as well (`RowRef::Shared`), and its unit
  test runs it beside field rows, sparse lanes and dense lanes.
- **One worker only.** `sig_f4_monte_carlo` returns `SigF4Error::Unsupported` above one worker. It
  never runs the exact engine in the mode's place. `parallel_cascade` is still refused.
- **Dropped:** the windowed test (`SketchZeros::window`, `--sketch-window`), item 3, closed as
  counted.
- **A silent fallback removed.** The tag accepted up to 64 sketch vectors, but the lane kernel holds
  at most 8 and reduced every row exactly above that. `MAX_SKETCHES` is now 8, so more is refused.

The rest (#1494's id-backed terms, #1569–#1571's switches) needed no change.

## 3. The original rows

Default gate, seeds 1 to 3, which rule the same rows. "Saved" is the share of the exact arm's
products not spent, the sketch's own and the sampled rows charged.

| Row | Zero rows | Ruled | Batches sketched | Saved | Sketch cost | Exact ÷ sketch |
|---|---:|---:|---:|---:|---:|---:|
| eco-13@m31 | 2036 | 1924 | 13 / 27 | 49.9% | 3.2% | 1.95 |
| katsura-12@m31 | 273 | 228 | 4 / 12 | 29.7% | 4.5% | 0.90 |
| gen-chandrasekhar-h-12@m31 | 4017 | 3289 | 6 / 13 | 66.7% | 4.5% | 1.19 |
| mq-full-12-s0@m31 | 1029 | 940 | 7 / 12 | 40.0% | 7.3% | 1.18 |
| noon-9@m31 | 683 | 0 | 0 / 17 | 0.0% | 0.0% | 1.00 |
| eco-13@w59 | 2036 | 1966 | 16 / 27 | 51.9% | 1.7% | 1.39 |
| katsura-12@w59 | 273 | 241 | 5 / 12 | 33.9% | 2.5% | 1.85 |
| gen-chandrasekhar-h-12@w59 | 4017 | 2992 | 6 / 13 | 67.6% | 2.2% | 1.62 |
| mq-full-12-s0@w59 | 1029 | 940 | 7 / 12 | 43.6% | 3.6% | 1.53 |
| noon-9@w59 | 683 | 0 | 0 / 17 | 0.0% | 0.0% | 0.98 |

The ruled counts and the saved shares are the tag's (`m37-sketch-lane-kernel.md` §3) to the row.
The clock column is noisier than the tag's: Katsura-12 reads 0.90 and 1.85 where the tag read 1.16
and 1.30, from one exact attempt on a shared machine.

## 4. Rows the gate was not tuned on

Declared and committed (`99f9a3c2`) before any was run: three tuned families one size off, and six
public-corpus systems of families the gate never saw. Seed 1. "Ungated" sketches every batch and
samples nothing; it is a count of what the gate gave up, not a mode.

| Row | Exact products (M) | Zero rows | Ruled | Batches sketched | Saved | Saved, ungated |
|---|---:|---:|---:|---:|---:|---:|
| gen-chandrasekhar-h-11@m31 | 274.4 | 1981 | 1474 | 5 / 12 | 62.3% | 68.1% |
| gen-chandrasekhar-h-13@m31 | 8,094.6 | 8100 | 7007 | 6 / 14 | 61.9% | 72.8% |
| mq-full-13-s0@m31 | 83,078.7 | 1796 | 1683 | 8 / 13 | 39.8% | 41.7% |
| sd-hairer-2@m31 | 751.0 | 339 | 0 | 0 / 29 | 0.0% | −45.4% |
| sd-signaltheory-f744@m31 | 1.8 | 195 | 0 | 0 / 9 | 0.0% | 21.8% |
| sd-singular-schwarz-11@m31 | 3.1 | 346 | 0 | 0 / 11 | 0.0% | −13.6% |
| gen-chandrasekhar-h-11@w59 | 274.4 | 1981 | 1804 | 6 / 12 | 66.4% | 72.5% |
| gen-chandrasekhar-h-13@w59 | 8,094.6 | 8100 | 6513 | 7 / 14 | 70.7% | 74.8% |
| mq-full-13-s0@w59 | 83,078.7 | 1796 | 1683 | 8 / 13 | 42.7% | 44.8% |
| sd-hairer-2@w59 | 751.0 | 339 | 0 | 0 / 29 | 0.0% | −21.9% |
| sd-signaltheory-f744@w59 | 1.8 | 195 | 0 | 0 / 9 | 0.0% | 40.5% |
| sd-singular-schwarz-11@w59 | 3.1 | 346 | 86 | 1 / 11 | 6.2% | 12.2% |

Phosphorylation-3, Verschelde's chemkin and Robot-romin have under 0.1 M products; their rows, and
every clock, are in [`tables.md`](../../research/1496-sketch-one-worker/tables.md). The sketch's
own structures peak at 284 MiB on Chandrasekhar-H 13 and 441 MiB on dense MQ 13 at 2^64 − 59,
the most of any row read so far.

## 5. Not proven

- **Any timing on x86**, and the 1.20x gate at 2^31 − 1, which rests on the lane's cost per
  product there.
- **Process memory.** The sketch's own peak is counted; the process peak is the bench host's.
- **A full-shape build.** The laptop built the narrow shape set (#1574), which `tools/bench-job`
  refuses in publication mode; the counts do not depend on it.

## 6. The bench-host stage

At this branch's head, one binary with both arms, full shape set, one worker, pinned. The original
rows' input tree is built as in `research/1496-lane-sketch/README.md`, which also yields the panel
catalog that `mq-full-13-s0` is read from; the other untuned rows are in
`research/m34-public-corpus/catalog.json`.

```sh
cargo build --release --features research-sigf4 --example m34_matrix
tools/bench-reserve.sh reserve
tools/bench-reserve.sh run zb-1496 8 python3 research/1496-sketch-one-worker/run.py \
  --bin target/release/examples/m34_matrix --commit <sha> --inputs inputs \
  --out tuned.jsonl --arms exact,gated --seeds 1 --attempts 5
tools/bench-reserve.sh run zb-1496 8 python3 research/1496-sketch-one-worker/run.py \
  --bin target/release/examples/m34_matrix --commit <sha> --panel catalog.json \
  --out untuned.jsonl --arms exact,gated --seeds 1 --attempts 5 \
  --rows gen-chandrasekhar-h-11,gen-chandrasekhar-h-13,mq-full-13-s0,sd-hairer-2,sd-signaltheory-f744,sd-singular-schwarz-11
tools/bench-reserve.sh release
```

Each attempt is one process:
`m34_matrix --catalog <record> --id <row>@<field> --workers 1 --wall-s 3600 --stages --engine sig`,
or `--engine sig-mc --seed 1`. The reply's `call_peak_rss_bytes` is the process memory. The gate is
#1496's as amended: 1.20x on two families at each of 2^31 − 1 and 2^64 − 59, Noon-9 no slower than
1.02x, every digest equal, process memory reported, and the untuned rows read. There is no 16-worker
read: above one worker the mode refuses.
