# msolve `-l 42` at 2³¹ − 1 returns a smaller ideal's basis where `rand()` is Park–Miller (#1593)

**Verdict:** adopted — `-l 42` is verified on the bench host's glibc build; the panel and
`MsolveSolver` refuse it at 2³¹ − 1 on Park–Miller hosts; msolve 0.12.0 has the same defect (§9)

**Measured at:** not a measurement. This note holds no time and no memory figure. Every count
below is deterministic. §1–§6 were taken at `7253659f` on a macOS 15.7 arm64 laptop, with msolve
0.11.0 (Homebrew), msolve `master` at `38cb9552` built there, and Singular 4.4.1; §7 at `bffdecae`
on the bench host; §9 on the bench host from `7249f332`, with msolve 0.12.0 (tag `v0.12.0`,
binary `dd49faeb…`).
**Issue:** #1593, laptop stage (items 1, 2, 4 and 5). Found by #1351's smoke
([`small-prime-panel.md`](small-prime-panel.md) §7).
**Scripts:** [`research/1593-msolve-l42-m31/`](../../research/1593-msolve-l42-m31/README.md).

## 1. Finding

`msolve -g 2 -l 42` at characteristic 2³¹ − 1 on macOS returns a wrong answer, on every run. Its
output is a set of polynomials inside the input ideal that generates a strictly smaller ideal: a
curve or a surface where the input has 16 or 64 points.

It is a defect in msolve that needs one property of the host's C library to show:

- msolve draws the multipliers of `-l 42`'s random row combinations as `rand() % p`.
- macOS's `rand()` is the Park–Miller generator, r′ = 16807·r mod 2³¹ − 1.
- At p = 2³¹ − 1 the two moduli are the same number. The multipliers are then a geometric
  progression in the field, so every combination msolve draws from a block of rows is a scalar
  multiple of the first one.

Replacing `rand()` and changing nothing else makes `-l 42` return the exact answer on every row
tried. The defect is in msolve's current `master` too, where it is worse.

No published figure in this repository rests on an affected answer (§5).

## 2. Reproducer

[`reproducer.ms`](../../research/1593-msolve-l42-m31/reproducer.ms):

```
x,y,z
2147483647
x^2+y,
x^2+z,
x^2+1
```

The ideal is two points: y = z = 1, x² = −1.

| `msolve -f reproducer.ms -t 1 -g 2` | Output |
|---|---|
| `-l 2` (exact), and `-l 44` | `[z − 1, y − 1, x² + 1]` |
| `-l 42` | `[y + 2060475296·z + 87008350, x² + 1]` |
| `-l 42`, `rand()` replaced | `[z − 1, y − 1, x² + 1]` |
| `-l 42`, `master` at `38cb9552` | `[y + 16807·z + 2147466839, x² + 1]` |

`-l 42`'s first element is (y − 1) + c·(z − 1), which is in the ideal; `z − 1` is not in what it
returns. The second reduced row was dropped. On `master` the coefficient c is 16807, the
generator's multiplier, in plain sight.

## 3. Mechanism

`-l 42` at a 31-bit prime is `probabilistic_sparse_dense_linear_algebra_ff_32`
(`src/neogb/io.c:945` in 0.11.0), whose reduction is
`probabilistic_sparse_dense_echelon_form_ff_32` (`src/neogb/la_ff_32.c:3685`):

1. The N rows to reduce are cut into ⌊√(N/3)⌋ + 1 blocks (`:3712`; N/3 is an integer division).
2. For each block of n rows it draws n nonzero multipliers `mull[j] = (int64_t)rand() % fc`
   (`:3741`), forms that combination of the block's rows, and reduces it.
3. A combination that reduces to a new pivot is kept and the block is drawn again. The first
   combination that reduces to zero ends the block (`:3778`), and its rows are freed.

On macOS `rand()` returns r′ = 16807·r mod M with M = 2³¹ − 1, for every seed.
[`randseq.c`](../../research/1593-msolve-l42-m31/randseq.c) checks it over 100,000 draws with the
default seed and with `srand(12345)`: all 100,000 hold. Values lie in [1, M − 1], so at `fc` = M
the reduction `% fc` changes nothing. The second draw of a block's n multipliers is then 16807ⁿ
times the first draw, entry by entry, modulo p. The second combination is 16807ⁿ times the first,
reduces to a multiple of the pivot the first one made, and comes out zero. **Each block yields at
most one pivot**, so a round keeps at most ⌊√(N/3)⌋ + 1 new elements whatever the rank of its
rows. msolve seeds with `srand` (`src/msolve/main.c:553`); the recurrence does not depend on the
seed, which is why the failure repeats exactly.

At any other prime `rand() % p` of the same sequence is not a geometric progression modulo p, and
`-l 42` agrees (§4). `-l 44` is a different routine that masks the draw to 15 bits
(`la_ff_32.c:2358`, `:2388`), and it agrees at 2³¹ − 1.

## 4. Bounds

**Rows, msolve 0.11.0.** `study.py rows` on the reproducer and on the five rows of #1351's smoke at
2³¹ − 1, with the smoke's own argv (`-t 1 -g 2 -l 42`), three runs a cell. H is `-l 42`'s output
and I the input ideal; the last five columns are Singular's (`std`, `reduce`, `dim`, `vdim`).

| Input | `-l 42` = `-l 2` at 1, 16 threads | `-l 44` = `-l 2` | `-l 42`, `rand()` replaced | Rounds, `-l 2` / `-l 42` | Most new in a round, `-l 2` / `-l 42` | H ⊆ I | I ⊆ ⟨H⟩ | H a basis of ⟨H⟩ | V(I) | V(H) |
|---|---|---|---|--:|--:|---|---|---|---|---|
| `reproducer.ms` | **no**, **no** | yes | yes | 1 / 1 | 2 / 1 | yes | **no** | yes | 2 points | dimension 1 |
| Katsura-5 | **no**, **no** | yes | yes | 5 / 5 | 4 / 1 | yes | **no** | **no** | 16 points | dimension 1 |
| Cyclic-5 | yes, yes | yes | yes | 14 / 252 | 6 / 2 | yes | yes | yes | 70 points | 70 points |
| Eco-6 | **no**, **no** | yes | yes | 10 / 9 | 6 / 2 | yes | **no** | yes | 16 points | dimension 2 |
| Noon-4 | yes, yes | yes | yes | 7 / 154 | 6 / 2 | yes | yes | yes | 73 points | 73 points |
| `mq-full-6-s0` | **no**, **no** | yes | yes | 7 / 5 | 10 / 2 | yes | **no** | **no** | 64 points | dimension 2 |

- **Wrong, not different.** On the four failing inputs H does not generate I, and on two of them
  H is not a Gröbner basis of what it does generate.
- **No `-l 42` round kept more elements than its block count**, on any row: 0 rounds of 426.
- **The two rows that agree are not unaffected.** Cyclic-5 and Noon-4 reach the right basis in 252
  and 154 rounds against 14 and 7. A time read on such a row would time the defect.
- **Threads do not matter:** `-t 16` fails on the same rows.
- **`rand()` is the cause.** With [`goodrand.c`](../../research/1593-msolve-l42-m31/goodrand.c)
  interposed (`DYLD_INSERT_LIBRARIES`), the same binary agrees on all six.

**Primes, msolve 0.11.0.** `study.py primes` on the reproducer: `-l 42` differs at 2³¹ − 1 alone.
It agrees at 2³¹ − 19, 2147483587, BabyBear (2013265921), KoalaBear (2130706433), 2³⁰ + 3, 65537,
65521, 40009, 32771 and 32749, at 1 and 16 threads; `-l 44` agrees at all eleven. #1351's smoke
agrees on all five rows at 32003, 40009, 65521 and 2³⁰ + 3.

**msolve `master` (`38cb9552`, still versioned 0.11.0).** The expression is unchanged, now at
`src/neogb/la_ff_common.c:2960`, and `master` also runs that pass on the input before the first
round ("input in echelon form"). All six inputs fail there, Cyclic-5 and Noon-4 included, each
with H ⊆ I, I ⊄ ⟨H⟩ and V(H) of dimension 1 to 4; with `rand()` replaced all six agree.

**Other sites, read and not run.** `la_ff_32.c:190` (the saturation code's kernel test) has the
same `rand() % fc`. `src/fglm/fglm_core.c` draws its vectors the same way (`:1328`, `:1348`), but
msolve's sparse FGLM refuses characteristics at or above 1,515,531,529, so 2³¹ − 1 does not reach
it.

**Linux, not run here.** Docker did not start on the laptop. glibc's `rand()` is `random()`, an
additive feedback generator and not this recurrence, so the mechanism predicts no failure there,
and the committed bench-host records agree with that (§5). The direct check is §7.

## 5. Exposure

`exposure.py` reads every committed `*.jsonl.gz` that holds a `msolve-prob-42` record and compares
its answer digest with every other arm's on the same row:

| Records | Field | Rows with a `-l 42` answer | Same as every other arm | Differs |
|---|---|--:|--:|--:|
| `research/1328-m36-i/comparands-msolve.jsonl.gz` | 2³¹ − 1 | 12 | 12 | 0 |
| `research/1424-m37-z0/comparands.jsonl.gz` | 2³¹ − 1 | 5 | 5 | 0 |
| `research/1424-m37-z0/comparands.jsonl.gz` | KoalaBear | 6 | 6 | 0 |
| `research/1566-m38-g/gf65521.jsonl.gz` | GF(65521) | 4 | 4 | 0 |

All 17 `-l 42` answers at 2³¹ − 1 that the repository publishes a time for were read on the bench
host and carry the digest every other arm gave. **No published figure rests on an affected
answer.** `research/1425-m37-i/msolve.md` reads `-l 42` by process wall with no digest, on
BabyBear rows only, a prime the mechanism does not touch.

Two cautions for a reader of those tables:

- The agreement on those 17 rows says the bench host's build is not affected. It does not say why;
  §7 does.
- `-l 42`'s multipliers are not the 15-bit values
  [`probabilistic-mechanisms-survey.md`](probabilistic-mechanisms-survey.md) gave for both
  probabilistic options. Those lines are `-l 44`'s. That note is corrected here.

## 6. What the #1351 panel does

`panel.py` now probes the host's `rand()` (`libc_rand_is_lehmer`: five draws against the
recurrence). Where it is the Park–Miller generator, `msolve-prob-42` at 2³¹ − 1 is a declared
refusal with this issue as its reason, on every row: an honest row and no time, because the two
rows that agree are slowed by the same defect (§4). Everywhere else the panel is unchanged, and
gate 1 still drops any row whose answers disagree.

On the laptop the smoke now exits 0: 75 of 75 task-rows agree, with `-l 42` refused on the five
rows at 2³¹ − 1. On a host whose probe is false the manifests are the declared ones, 60 rows an
arm at T1.

## 7. The bench host: `-l 42` verified (M44)

Run at `bffdecae` on the bench host (Fedora, glibc 2.43, x86_64) against the pinned msolve 0.11.0
(`tools/external/provision.sh`, tarball `0f32011c…`, binary `557470de…`, the build M43's campaign
used), Singular 4.4.1. Counts and digests only, no time.

- `randseq`: r′ = 16807·r mod p on **0 of 100,000** draws, with the default seed and with
  `srand(12345)`. glibc's `rand()` is not Park–Miller.
- `study.py rows` on the reproducer and the five rows of #1351's smoke at 2³¹ − 1: `-l 42` prints
  `-l 2`'s basis on all six at 1 and 16 threads, with the same round count as `-l 2` (Katsura-5
  5 / 5, Eco-6 10 / 10, `mq-full-6-s0` 7 / 7, Cyclic-5 14 / 14, Noon-4 7 / 7). H ⊆ I, I ⊆ ⟨H⟩, and
  V(H) = V(I) on every row. `-l 44` agrees on all six.
- `panel.py smoke`: 75 of 75 task-rows agree, none refused for #1593. At 2³¹ − 1 the T1 digest of
  `msolve-prob-42` equals Zeebra's F4, `msolve-exact` and Singular's on Katsura-5 (`47bc6cbe…`),
  Eco-6 (`58dcf62f…`) and `mq-full-6-s0` (`03c1fbf9…`), and on Cyclic-5 and Noon-4.

**Decision for M44 (#2144, §3 F):** `-l 42` at 2³¹ − 1 is verified on the pinned build on the
bench host. The campaign's comparand arm is exact `-l 2` in any case. `MsolveSolver` refuses a
`-l 42` tool cap at 2³¹ − 1 on a host whose `rand()` probes as Park–Miller (or cannot be probed),
so a laptop read cannot use the unverified configuration; the verified alternatives there are
`-l 2` and `-l 44`. `test_a_real_msolve_l42_at_mersenne31_agrees_with_zeebra_or_is_refused`
re-checks Katsura-5 wherever msolve is installed.

The commands, kept for a re-check on another host:

```sh
D=research/1593-msolve-l42-m31; MS=~/.local/opt/zeebra-ext/bin/msolve
cc -O1 -o /tmp/randseq $D/randseq.c && /tmp/randseq      # expect 0 of 100000 on glibc
python3 $D/study.py rows --msolve $MS --singular "$(command -v Singular)" $D/reproducer.ms
```

Both held on the bench host, so §5's `msolve-prob-42` cells at 2³¹ − 1 stand: equal round counts
mean those rows were not slowed by the defect either. On a host where either fails, the cells read
there need a second look, digest agreement or not. The smoke rows are what
`panel.py smoke --out <dir>` writes under `<dir>/m31/`.

## 8. Report for upstream (filing is the owner's)

> **`-l 42` returns a wrong Gröbner basis at characteristic 2³¹ − 1 when libc's `rand()` is the
> Park–Miller generator (macOS, BSD)**
>
> msolve 0.11.0 (Homebrew, macOS 15.7 arm64) and `master` at `38cb9552`.
>
> ```
> $ cat in.ms
> x,y,z
> 2147483647
> x^2+y,
> x^2+z,
> x^2+1
> $ msolve -f in.ms -g 2 -l 2
> [1*z^1+2147483646,
> 1*y^1+2147483646,
> 1*x^2+1]:
> $ msolve -f in.ms -g 2 -l 42
> [1*y^1+2060475296*z^1+87008350,
> 1*x^2+1]:
> ```
>
> `probabilistic_sparse_dense_echelon_form` draws its multipliers as `(int64_t)rand() % fc`
> (`la_ff_32.c:3741` in 0.11.0, `la_ff_common.c:2960` on `master`). On macOS `rand()` is
> r′ = 16807·r mod 2³¹ − 1, so at `fc` = 2³¹ − 1 the multipliers are a geometric progression
> modulo `fc`: the second combination drawn from a block is 16807ⁿ times the first, reduces to
> zero, and the block ends with one pivot whatever its rank. The output generates a strictly
> smaller ideal. `-l 44` masks its draws to 15 bits and is correct; so is `-l 42` at every other
> prime tried. Interposing a different `rand()` makes `-l 42` correct. On `master` the same pass
> runs on the input, and Katsura-5, Cyclic-5, Eco-6 and Noon-4 fail as well.
>
> A generator private to msolve, or multipliers that are not a fixed function of consecutive
> `rand()` outputs modulo the field's own prime, would remove it. The saturation code's kernel
> test (`la_ff_32.c:190`) and the FGLM vectors (`fglm_core.c`) use the same expression.

## 9. msolve 0.12.0: the defect is still there (#2256)

0.12.0 rewrote the linear algebra and made the signature-based F4 the default, so the question
was asked again of the pinned 0.12.0 binary (`tools/external/provision.sh`, tag `v0.12.0`, commit
`ee8e27aa…`, binary `dd49faeb…`, built with `-O2 -march=native`). The bench host's `rand()` is
glibc's, so the Park–Miller generator was interposed: `parkmiller.c` is `rand()` and `srand()` as
macOS ships them, loaded with `LD_PRELOAD`. The shim was checked first against 0.11.0, where it
reproduces §1's wrong answer on the reproducer.

| Run on `reproducer.ms` at 2³¹ − 1 | 0.12.0 output |
|---|---|
| `-l 2`, either `rand()` | `[z − 1, y − 1, x² + 1]`, the ideal |
| `-l 42`, glibc `rand()` | the same |
| `-l 42`, Park–Miller, 1 and 16 threads | `[y + 16807·z + 2147466839, x² + 1]`, a curve |
| `-l 42`, Park–Miller, `--signature-f4 0` | the same curve |
| `-l 44`, `-l 45`, `-l 46`, Park–Miller | the ideal |
| `-l 42`, Park–Miller, at 2147483629 | the ideal |

The cause is where §3 put it. `probabilistic_sparse_dense_echelon_form` (`src/neogb/la_ff_common.c`
in 0.12.0) still draws each multiplier as `rand() % fc`; the 15-bit mask that 0.12.0 introduces
(`LA_RANDOM_MULTIPLIER`) is applied on the `-l 44` path only. The signature engine does not avoid
it, because `-l 42` selects the same routine under either.

**Decision:** the refusal in `MsolveSolver::run` and in `panel.py` stays as it is, and §8's report
for upstream holds for 0.12.0 with the file name changed. `study.py`'s round counter reads
0.11.0's `-v 2` table and finds no rounds in 0.12.0's; its basis comparison is unaffected.

```sh
D=research/1593-msolve-l42-m31; MS=~/.local/opt/zeebra-ext/bin/msolve-0.12.0
cc -shared -fPIC -o /tmp/parkmiller.so $D/parkmiller.c
LD_PRELOAD=/tmp/parkmiller.so $MS -f $D/reproducer.ms -g 2 -l 42 -o /dev/stdout   # the curve
LD_PRELOAD=/tmp/parkmiller.so $MS -f $D/reproducer.ms -g 2 -l 2 -o /dev/stdout    # the ideal
```
