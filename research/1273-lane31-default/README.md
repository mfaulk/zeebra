# #1273: default adoption of the 31-bit lane

**Measured at:**
- forced-on read and its sizing probe: `0ebc8080` (tag `measured/1273-forced`), main with #1183's lane off at every preset.
- per-batch diagnostic: `0ebc8080`, a non-LTO `research-sigf4-split` build.
- rule read: `be8442c1` (tag `measured/1273-rule`), the candidate rebased onto main `4247f67c`: the lane on by default in the signature engine, under the reuse rule.

**Mode:** every figure here is **development mode** (`tools/bench-job`, CCDs 1–2 reserved, other agents compiling on the rest of the host). The decisions rest on on ÷ off ratios paired per repetition. No time below is a publication figure.

**Plan:** [`MILESTONE-FINITE-FIELD-COMPETITIVENESS.md`](../../docs/MILESTONE-FINITE-FIELD-COMPETITIVENESS.md) §9.1 (the common default-adoption gate, with Amendment 1's dispatch gate), §9.5 and §9.8. The regime side is [`research/1183-m35-lane31/`](../1183-m35-lane31/README.md). The declarations were posted on #1273 before each read ran.

## Decision
- **Signature engine: on by default, under the reuse rule.** `SigF4Options::prime31_lane` and `F4Options::signature_prime31_lane` (what `GradedEngine::Adaptive` passes on) are on; `prime31_lane_min_reuse` is 4. The rule read passes §9.1 on every control and held-out row at both worker counts (§3).
- **Conventional F4: stays off at every preset.** `F4Options::prime31_lane` fails §9.1 on Noon-6 and Noon-8 at one worker, and no rule was tried for it (§4, #1308).
- **Worst control under the rule:** one worker, mq-random-9-s9 @ m31, 1.034 (0.979–1.050), a 0.1 ms solve at the bound; 16 workers, cyclic-7 @ m31, 1.018 (0.997–1.036), which is on the conventional route; the worst on the signature route is noon-6 @ m31, 0.999 (0.967–1.034).
- **Not covered:** the read is of `be8442c1`. `main` has since changed Adaptive's WorkerCrossover routing (#1282) and the final interreduction (#1310); neither touches the lane or the rule, and neither was re-measured.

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
`decide.py rule rule.jsonl.gz` scores it. One binary at `be8442c1`; `off` = `adaptive --no-lane31`, `rule` = `adaptive` with library defaults. Three sessions, pooled by (job, repetition):
- `67bf3c75e052`: 33 rows, 9 repetitions, 1269 attempts, 159 contaminated (12.5%);
- `28adaff60d44`: mq-random-9-s9 at both fields, 45 repetitions as amended before the read (a 0.1 ms solve), 360 attempts, 28 contaminated;
- `ad7759a2b955`: the declared 12-repetition extension for the three rows that straddled 1.05 after nine, all at 16 workers and 2³¹ − 1: Noon-6 0.998 (0.965–1.052), Katsura-8 1.027 (1.015–1.104), Eco-8 1.021 (0.999–1.100). 144 attempts, 19 contaminated.

**Result: pass.** Every control and held-out row has its upper bound at or under 1.05 at both worker counts, with one digest per row and both arms complete.

| Row | role | Adaptive's route, 1 w / 16 w | off, 1 w (s) | `rule ÷ off`, 1 w | 16 w | worst RSS | n |
|---|---|---|---:|---|---|---:|---:|
| noon-6 @ m31 | control | sig/sig | 0.0059 | 1.002 (0.993–1.013) | 0.999 (0.967–1.034) | 1.11 | 16 |
| noon-6 @ babybear | control | sig/sig | 0.0057 | 1.000 (0.989–1.028) | 0.981 (0.959–0.997) | 1.00 | 6 |
| noon-8 @ m31 | control | sig/sig | 0.1965 | 0.999 (0.990–1.005) | 1.004 (0.981–1.020) | 1.00 | 6 |
| noon-8 @ babybear | control | sig/sig | 0.19 | 1.004 (0.995–1.008) | 1.002 (0.994–1.013) | 1.01 | 6 |
| katsura-8 @ m31 | control | sig/sig | 0.0037 | 0.901 (0.893–0.905) | 0.996 (0.971–1.025) | 1.12 | 16 |
| katsura-8 @ babybear | control | sig/sig | 0.0038 | 0.833 (0.829–0.845) | 0.997 (0.925–1.018) | 1.00 | 5 |
| cyclic-6 @ m31 | control | F4/F4 | 0.0039 | 1.000 (0.996–1.003) | 1.002 (0.993–1.006) | 1.17 | 7 |
| cyclic-6 @ babybear | control | F4/F4 | 0.004 | 0.997 (0.989–1.011) | 0.995 (0.987–0.999) | 0.99 | 8 |
| cyclic-7 @ m31 | control | F4/F4 | 0.2204 | 0.998 (0.990–1.011) | 1.018 (0.997–1.036) | 1.02 | 5 |
| cyclic-7 @ babybear | control | F4/F4 | 0.2426 | 1.010 (0.986–1.018) | 1.019 (0.997–1.026) | 1.03 | 6 |
| mq-random-9-s9 @ m31 | control | sig/sig | 0.0001 | 1.034 (0.979–1.050) | 0.975 (0.944–1.007) | 0.99 | 36 |
| mq-random-9-s9 @ babybear | control | sig/sig | 0.0001 | 0.978 (0.958–0.997) | 0.956 (0.917–0.999) | 1.06 | 29 |
| mq-random-10-s10 @ m31 | control | sig/F4 | 0.26 | 0.779 (0.773–0.792) | 0.995 (0.973–1.010) | 1.01 | 7 |
| mq-random-10-s10 @ babybear | control | sig/F4 | 0.2701 | 0.733 (0.721–0.737) | 1.007 (0.984–1.017) | 0.99 | 9 |
| mq-random-11-s11 @ babybear | control | sig/sig | 20.38 | 0.722 (0.717–0.725) | 0.811 (0.806–0.816) | 1.08 | 6 |
| noon-7 @ m31 | held-out | sig/sig | 0.0336 | 0.993 (0.988–1.004) | 0.995 (0.986–1.006) | 1.01 | 8 |
| noon-7 @ koalabear | held-out | sig/sig | 0.0327 | 0.990 (0.977–1.007) | 0.983 (0.975–1.007) | 0.93 | 9 |
| noon-9 @ m31 | held-out | sig/sig | 1.443 | 0.993 (0.980–1.013) | 1.003 (0.993–1.010) | 1.00 | 8 |
| noon-9 @ koalabear | held-out | sig/sig | 1.367 | 1.004 (0.984–1.013) | 1.005 (0.999–1.012) | 1.00 | 6 |
| katsura-7 @ m31 | held-out | sig/sig | 0.0012 | 1.012 (0.998–1.017) | 1.013 (0.935–1.030) | 1.09 | 5 |
| katsura-7 @ koalabear | held-out | sig/sig | 0.0011 | 0.992 (0.988–1.011) | 0.989 (0.852–1.012) | 1.01 | 4 |
| katsura-11 @ m31 | held-out | sig/sig | 0.4815 | 0.648 (0.629–0.656) | 0.995 (0.993–1.004) | 1.00 | 4 |
| katsura-11 @ koalabear | held-out | sig/sig | 0.5736 | 0.515 (0.513–0.538) | 0.999 (0.990–1.008) | 1.04 | 3 |
| eco-8 @ m31 | held-out | sig/sig | 0.0027 | 1.007 (1.001–1.013) | 1.000 (0.990–1.018) | 1.06 | 11 |
| eco-8 @ koalabear | held-out | sig/sig | 0.0027 | 1.002 (1.000–1.009) | 0.987 (0.956–1.012) | 1.01 | 7 |
| eco-11 @ m31 | held-out | sig/sig | 0.2514 | 0.826 (0.822–0.834) | 0.936 (0.922–0.947) | 1.00 | 7 |
| eco-11 @ koalabear | held-out | sig/sig | 0.277 | 0.747 (0.737–0.753) | 0.896 (0.880–0.901) | 1.00 | 7 |
| mq-random-10-s3 @ m31 | held-out | sig/F4 | 1.903 | 0.727 (0.722–0.728) | 1.000 (0.994–1.011) | 1.04 | 7 |
| mq-random-10-s3 @ koalabear | held-out | sig/F4 | 1.944 | 0.680 (0.676–0.682) | 1.000 (0.994–1.007) | 1.00 | 7 |
| mq-random-9-s2 @ m31 | held-out | sig/sig | 0.5624 | 0.884 (0.876–0.897) | 0.956 (0.951–0.961) | 1.01 | 8 |
| mq-random-9-s2 @ koalabear | held-out | sig/sig | 0.5518 | 0.828 (0.821–0.832) | 0.943 (0.937–0.950) | 1.02 | 8 |
| katsura-12 @ m31 | positive | sig/sig | 3.16 | 0.560 (0.552–0.565) | 0.916 (0.914–0.928) | 1.00 | 8 |
| eco-12 @ babybear | positive | sig/sig | 1.607 | 0.682 (0.677–0.685) | 0.780 (0.776–0.782) | 1.01 | 7 |
| gen-chandrasekhar-h-12 @ p31 | positive | sig/sig | 4.697 | 0.770 (0.759–0.772) | 0.999 (0.996–1.012) | 1.00 | 5 |

- **Held out:** Noon-7, Noon-9, Katsura-7, Katsura-11, Eco-8, Eco-11, mq-random-10-s3 and mq-random-9-s2, at 2³¹ − 1 and KoalaBear. None was run with the rule before it was frozen.
- **Rows on the conventional route** (`F4`): the rule only acts in the signature engine, so where Adaptive goes straight to conventional F4 the two arms run the same code and the row measures noise. They are in the table because the declaration listed them.
- **Retention (§9.5 clause 1)**, signature engine at one worker, medians: the rule must keep 90% of the forced lane's saving, D ≤ L + 0.10 (F − L).

| Row | lane off, F (s) | rule, D (s) | forced, L (s) | allowed D (s) | lane batches, rule / forced / all |
|---|---:|---:|---:|---:|---|
| katsura-12 @ m31 | 3.162 | 1.772 | 1.767 | 1.907 | 9 / 12 / 12 |
| eco-12 @ babybear | 1.607 | 1.101 | 1.091 | 1.143 | 13 / 25 / 25 |
| gen-chandrasekhar-h-12 @ p31 | 4.692 | 3.618 | 3.616 | 3.723 | 11 / 13 / 13 |

- **RSS, clause 2 by the letter:** one line is over 1.15, Cyclic-6 @ m31 at 16 workers, 1.169. It is on the conventional route, and the `off` arm's own max ÷ min there is 1.188. Peak RSS is bimodal within one arm on 6–9 MiB processes, so a row fails clause 2 only when its ratio also exceeds that spread. This reading was adopted mid-read and flagged on #1273.
- **A void session came first.** `112e3c9c3013` at `a51b0824` (the candidate before a rebase) had 292 of 1269 attempts contaminated, 23%, over the 20% line. It decides nothing and no figure from it is used. `main` then moved the engine under the candidate (#1254, #1276), so the read was rerun whole on the rebased commit rather than on the same binary.
- **Marginal row:** mq-random-9-s9 @ m31 at one worker, 1.034 (0.979–1.050) over 45 pairs. The solve is 0.1 ms; BabyBear reads 0.978 (0.958–0.997) on the same row.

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
