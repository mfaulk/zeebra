# #1273: default adoption of the 31-bit lane

**Measured at:**
- forced-on read and its sizing probe: `0ebc8080` (tag `measured/1273-forced`), main with #1183's lane off at every preset.
- per-batch diagnostic: `0ebc8080`, a non-LTO `research-sigf4-split` build.
- rule read: `be8442c1` (tag `measured/1273-rule`), the candidate rebased onto main `4247f67c`: the lane on by default in the signature engine, under the reuse rule.

**Mode:** every figure here is **development mode** (`tools/bench-job`, CCDs 1–2 reserved, other agents compiling on the rest of the host). The decisions rest on on ÷ off ratios paired per repetition. No time below is a publication figure.

**Plan:** [`MILESTONE-FINITE-FIELD-COMPETITIVENESS.md`](../../docs/MILESTONE-FINITE-FIELD-COMPETITIVENESS.md) §9.1 (the common default-adoption gate, with Amendment 1's dispatch gate), §9.5 and §9.8. The regime side is [`research/1183-m35-lane31/`](../1183-m35-lane31/README.md). The declarations were posted on #1273 before each read ran.

## Decision
**Pending.** The rule read (bench-jobs `67bf3c75e052` and `28adaff60d44`, `be8442c1`) has not run yet. RULE_DECISION

## 1. Forced-on read: the lane on every batch fails §9.1 on Noon
`read.py inputs|manifest --read forced|extract` writes and extracts it; `decide.py forced forced.jsonl.gz` scores it. Bench-job `aca142ec4862`:
- one binary; `lane` = `adaptive --lane31`, `f4lane` = `f4 --lane31`, each against the same engine without the flag;
- 9 repetitions, arms rotated, at 1 and 16 workers (CPUs 8–23);
- 1152 of 1152 attempts complete; 219 flagged contaminated and dropped (19.0%, under the 20% void line), mostly the clock rule on millisecond attempts;
- one basis digest per row across every arm and worker count.

On ÷ off library-call time, paired per repetition, with the 95% bootstrap interval (`bench_stats.paired_ratio`). **Bold** fails §9.1: upper bound above 1.05, or median peak RSS above 1.15×. `n` is the fewest clean pairs behind any cell of the row.

| Row | role | Adaptive's route, 1 w / 16 w | off, 1 w (s) | `lane ÷ adaptive`, 1 w | 16 w | `f4lane ÷ f4`, 1 w | 16 w | worst RSS | n |
|---|---|---|---:|---|---|---|---|---:|---:|
| noon-6 @ m31 | control | sig/sig | 0.0062 | **1.136 (1.134–1.143)** | **1.078 (1.034–1.096)** | **1.094 (1.083–1.098)** | 1.007 (0.976–1.036) | 1.11 | 6 |
| noon-6 @ babybear | control | sig/sig | 0.0061 | **1.115 (1.110–1.123)** | **1.074 (1.034–1.119)** | **1.087 (1.082–1.093)** | **1.025 (1.001–1.050)** | 1.10 | 6 |
| noon-8 @ m31 | control | sig/sig | 0.2072 | **1.121 (1.102–1.132)** | **1.095 (1.082–1.111)** | **1.090 (1.087–1.096)** | 1.037 (1.025–1.046) | 1.06 | 4 |
| noon-8 @ babybear | control | sig/sig | 0.199 | **1.090 (1.090–1.093)** | **1.105 (1.095–1.105)** | **1.066 (1.059–1.075)** | 1.011 (1.002–1.030) | 1.13 | 3 |
| katsura-8 @ m31 | control | sig/sig | 0.0038 | 0.877 (0.872–0.885) | **1.056 (1.008–1.063)** | 0.809 (0.807–0.812) | 0.976 (0.960–1.018) | 1.01 | 6 |
| katsura-8 @ babybear | control | sig/sig | 0.0039 | 0.821 (0.817–0.828) | **1.048 (0.986–1.089)** | 0.764 (0.759–0.766) | 0.959 (0.953–0.964) | 1.15 | 8 |
| cyclic-6 @ m31 | control | F4/F4 | 0.0039 | 0.935 (0.928–0.945) | 0.947 (0.940–0.954) | 0.942 (0.940–0.950) | 0.939 (0.933–0.957) | 1.00 | 7 |
| cyclic-6 @ babybear | control | F4/F4 | 0.004 | 0.932 (0.924–0.941) | 0.919 (0.906–0.927) | 0.937 (0.924–0.940) | 0.930 (0.928–0.932) | 1.00 | 7 |
| cyclic-7 @ m31 | control | F4/F4 | 0.227 | 0.608 (0.604–0.610) | 0.998 (0.988–1.010) | 0.608 (0.584–0.611) | 1.000 (0.977–1.008) | 1.05 | 3 |
| cyclic-7 @ babybear | control | F4/F4 | 0.2521 | 0.564 (0.563–0.566) | 1.004 (0.987–1.013) | 0.561 (0.557–0.564) | 1.005 (0.990–1.014) | 1.05 | 3 |
| mq-random-9-s9 @ m31 | control | sig/sig | 0.0001 | **1.046 (1.007–1.108)** | **1.053 (1.014–1.110)** | **0.966 (0.914–1.059)** | **1.182 (1.000–1.257)** | 1.13 | 6 |
| mq-random-9-s9 @ babybear | control | sig/sig | 0.0001 | **1.041 (0.993–1.092)** | **1.025 (0.926–1.109)** | **1.006 (0.887–1.134)** | **1.075 (0.913–1.192)** | 1.23 | 6 |
| mq-random-10-s10 @ m31 | control | sig/F4 | 0.252 | 0.815 (0.810–0.824) | 0.996 (0.979–1.011) | 0.594 (0.590–0.598) | 0.997 (0.982–1.028) | 1.09 | 4 |
| mq-random-10-s10 @ babybear | control | sig/F4 | 0.2797 | 0.713 (0.699–0.720) | 1.002 (0.987–1.018) | 0.542 (0.541–0.547) | 0.995 (0.995–1.001) | 1.08 | 5 |
| katsura-12 @ m31 | positive | sig/sig | 3.345 | 0.553 (0.552–0.553) | 0.920 (0.915–0.931) | — | — | 1.00 | 2 |
| eco-12 @ babybear | positive | sig/sig | 1.877 | 0.636 (0.636–0.637) | 0.765 (0.758–0.778) | 0.602 (0.596–0.609) | 1.004 (0.995–1.007) | 1.00 | 2 |
| gen-chandrasekhar-h-12 @ p31 | positive | sig/sig | 5.242 | 0.758 (0.746–0.769) | 0.975 (0.968–0.996) | — | — | 1.00 | 3 |

- **Signature route:** Noon-6 and Noon-8 lose 7–14% at both primes and both worker counts, and every lower bound but Noon-6's at 16 workers (1.034) is above 1.05. Katsura-8 at 16 workers reads 1.05–1.06×.
- **Conventional F4:** Noon-6 and Noon-8 lose 7–9% at one worker, with lower bounds above 1.05. Peak RSS rises up to 1.13× on those rows (Noon-8 @ BabyBear), the reducer-block copy.
- **mq-random-9-s9** is a 100 µs call. Its intervals are ±5–14% wide, so it resolves nothing at 9 repetitions.
- **Where the lane wins:** Cyclic-7, mq-random-10 and Katsura-8 at one worker, 0.54–0.88× on both engines, beside the positive rows' 0.55–0.76×.
- **mq-random-11** stayed at the probe's one repetition (`probe.jsonl.gz`, bench-job `a7642fe44a98`): `lane ÷ adaptive` 0.17–0.81, `f4lane ÷ f4` 0.53–1.01. The read had already failed on Noon and those rows cost about 100 bench-minutes; the amendment is on #1273. §3 reads them at 9 repetitions with the rule applied.

Under §9.1 Amendment 1 a control with the mechanism forced on decides nothing. It specifies the rule.

## 2. Why Noon loses, and the rule
`batches.py table batches.jsonl.gz`. One run per arm of the forced signature engine at m31 and one worker, with per-batch clocks. Diagnostic only: an unpinned build with split clocks.

| Row | elimination (ms) | forced ÷ field | products ÷ entry | on the longest batch | ≥ 2 | ≥ 4 | ≥ 8 | ≥ 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| noon-6 | 1.2 | 1.592 | 1.0 | 1.2 | 1.000 (0/11) | 1.000 (0/11) | 1.000 (0/11) | 1.000 (0/11) |
| noon-8 | 37.7 | 1.641 | 1.3 | 0.8 | 1.068 (2/15) | 1.000 (0/15) | 1.000 (0/15) | 1.000 (0/15) |
| katsura-8 | 2.0 | 0.613 | 8.4 | 12.6 | 0.614 (5/8) | 0.614 (5/8) | 0.686 (3/8) | 1.000 (0/8) |
| katsura-10 | 70.2 | 0.397 | 21.4 | 36.3 | 0.393 (7/10) | 0.393 (7/10) | 0.456 (5/10) | 0.456 (5/10) |
| eco-10 | 30.7 | 0.640 | 15.4 | 31.9 | 0.644 (8/19) | 0.645 (7/19) | 0.644 (6/19) | 0.649 (5/19) |
| cyclic-7 | 58.7 | 0.391 | 20.3 | 26.3 | 0.390 (15/21) | 0.390 (14/21) | 0.546 (10/21) | 0.586 (7/21) |
| mq-random-10-s10 | 225.0 | 0.656 | 24.9 | 55.6 | 0.625 (7/11) | 0.625 (6/11) | 0.625 (6/11) | 0.645 (4/11) |

- **Columns:** elimination is setup plus both reduction passes, summed over batches. Products ÷ entry is coefficient products over matrix entries. The last four columns are forced ÷ field recomputed with the lane only on the batches a threshold admits, and how many it admits.
- **The mechanism:** putting a batch in lane form is one serial pass over its entries. Noon spends about one product per entry, so nothing repays the pass. The other rows spend 8–25.
- **What does not separate them:** batch size, density and mean row length. Noon-8's losing batches hold 150,000–490,000 entries, which is why #1123's entry threshold let them through.

**The rule.** A batch takes the lane when the batch before it predicts at least 4 products per entry and per worker:

```
previous products ÷ (previous entries × previous targets) × this batch's targets ≥ 4 × workers
```

- A run's first batch never takes it. The cost is one sum over row lengths per batch.
- **4** is the largest simulated threshold that keeps every row's forced saving, and it turns the lane off on every Noon batch.
- **Per worker** was added after Katsura-8 at 16 workers read 1.05–1.06× forced on: the pass is serial and a team shares the products.
- It is `SigF4Options::prime31_lane_min_reuse`; 0 forces the lane on every batch.
- **Rows it was chosen on:** the seven above at m31, and Katsura-8 at 16 workers. Katsura-9 @ KoalaBear and Eco-9 @ m31 were also run with it, so they are not held out.

## 3. Rule read
Pending. RULE_SECTION

## 4. Conventional F4
`F4Options::prime31_lane` stays off at every preset.
- **Blocking rows:** Noon-6 and Noon-8 at one worker, 1.066–1.094× with lower bounds 1.059–1.087 (§1).
- **RSS:** up to 1.13× on those rows, inside §9.1's 1.15 but above #1183's +9%.
- **No rule was tried.** The issue allowed one gate, and it went to the route Adaptive takes on the regime rows. F4's lane pass replaces a structured forward pass and has no per-batch product count to predict from. A rule for it is #1308.

## Reproduce
```sh
C=<commit>; T=/buildcache/cargo-target/zeebra-1273
git archive -o $T/src.tar $C && mkdir -p $T/src && tar -xf $T/src.tar -C $T/src
(cd $T/src && CARGO_TARGET_DIR=$T/target RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 \
  cargo build --release --locked --features research-sigf4 --example m34_matrix --example m33_qualify -j24)
python3 research/1273-lane31-default/read.py inputs --qualify $T/target/release/examples/m33_qualify --out $T/inputs
python3 research/1273-lane31-default/read.py manifest --read rule --binary $T/target/release/examples/m34_matrix \
  --commit $C --inputs $T/inputs --agent "$(scripts/agent/zb-claim.sh id)" > $T/rule.json
tools/bench-job submit $T/rule.json && tools/bench-reserve.sh reserve
setsid nohup tools/bench-job run <job-id> > /buildcache/bench-jobs/<job-id>.log 2>&1 < /dev/null &
python3 research/1273-lane31-default/read.py extract --job-dir /buildcache/bench-jobs/<job-id> > rule.jsonl
python3 research/1273-lane31-default/decide.py rule rule.jsonl
tools/bench-reserve.sh release
```
