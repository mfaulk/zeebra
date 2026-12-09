# Where the 64-bit pivot loop lands in a build (#1488)

**Verdict:** adopted. Both 64-bit field kernels start on cache-line boundaries.

**Status:** fixed for the two pivot kernels. Each now starts on a 64-byte line, so its position no
longer depends on code elsewhere in the crate. Three trees
that differ outside the kernels now agree within 0.4% on Katsura-12, dense MQ-12 and Eco-13 at
2⁶⁴ − 59; without the fix the same three spread 1.3% on dense MQ-12 (§4).
**Measured at:** Zeebra `cf893e9f`, `eeb26560`, `c0635946` (the inlined loop, §1), `66549b26`,
`0d33ead8`, `02487dce` (the out-of-line kernels, §2) and `4395c20d` (the fix, §3; tag
`measured/1488-kernel-alignment`); `m34_matrix --engine adaptive --workers 1`, built `--release`
(thin LTO, 16 codegen units) from a `git archive` of each commit, rustc 1.99.1. Threadripper PRO
5995WX (Zen 3), **development mode**: one process on CPU 8 inside a `bench-reserve` reservation
of CCDs 1–2, with other sessions building and measuring on the rest of the machine, 2026-12-03.
Figures are user-mode cycles from `perf stat`, which held to ±0.3% between rounds where the
seconds moved by 5% with the package clock. The seconds are not publication figures.

Evidence: [`research/1488-eliminate-placement/`](../../research/1488-eliminate-placement/README.md).

## 1. The loop the issue measured

At `cf893e9f` and `eeb26560` the pivot loop was inlined into `Engine::eliminate`. Its 31
instructions are byte for byte the same in both builds, 107 bytes long, and so is the loop at
`c0635946`. Only where it starts against a 64-byte line differs:

| Build | Loop starts at | 64-byte lines it touches | Katsura-12 `w59`, cycles | ÷ `cf893e9f` |
|---|---:|---:|---:|---:|
| `cf893e9f` | +0x32 | 3 | 14.75 G | 1.000 |
| `eeb26560` | +0x22 | 3 | 15.15 G | 1.027 |
| `c0635946` | +0x02 | 2 | 14.61 G | 0.990 |

Cycles are the median of 5 rounds and the ratio the median of the per-round ratios.
Instructions are 55.16–55.19 G in all three. So the issue's 3–5% is the position of one loop,
16 bytes apart between the fast and the slow build, and a later commit put it back.

What the position does not change, from `perf stat` on the same row (two runs each):

| Counter (user mode) | `cf893e9f` | `eeb26560` | `c0635946` |
|---|---:|---:|---:|
| Branch misses | 26.1–26.4 M | 25.7–26.8 M | 25.1–25.6 M |
| L1 BTB corrections | 3.39–3.44 G | 3.42–3.43 G | 3.43–3.57 G |
| Store-to-load conflicts (`ls_bad_status2.stli_other`) | 0.234–0.245 G | 0.227–0.229 G | 0.248–0.249 G |
| Op-cache accesses | 7.02–7.05 G | 7.03–7.07 G | 5.44–5.46 G |
| Op-cache misses | 0.046–0.048 G | 0.051–0.052 G | 0.037–0.042 G |
| Front-end stalled cycles | 0.199–0.201 G | 0.217–0.225 G | 0.186–0.191 G |

That answers the issue's first question in the negative for two of its three candidates:

- **Not 4K aliasing** between the row and the pivot. The slow build has the fewest store-to-load
  conflicts, and the data addresses do not depend on where the code is.
- **Not the number of lines the loop spans.** `cf893e9f` and `eeb26560` both span three and differ
  by 3%; `c0635946` spans two and equals `cf893e9f`.
- **It is the loop's alignment**, in the sense that nothing else differs. Which property of the
  position costs the cycles was not established. The counters above account for at most 0.02 G
  of the 0.45 G. The one visible difference is that in the slow build a line boundary falls inside
  the loop's 10-byte `movabs`, and in the fast builds it falls inside a 5-byte or 4-byte
  instruction or between two.

The listings are `loop-*.txt` in the evidence directory.

## 2. The kernels as they are now

#1415 moved the loop out of line (`subtract_shared` and `subtract_field`, `#[inline(never)]`) for
a different reason, after this issue was filed. That removed the dependence on the rest of
`eliminate`, but a function is aligned to 16 bytes, so a build still puts each kernel at one of
four offsets against the 64-byte lines: `subtract_shared` starts at +0x20 in `66549b26` and +0x10
in `02487dce`.

To read all four, `pin.py` builds `02487dce` four times with the kernels started on a 64-byte line
and then moved 0, 16, 32 or 48 bytes by no-ops. Cycles ÷ the unpinned `02487dce`, median of the
per-round ratios with its range (7 rounds on Katsura-12, 3 on the others):

| Kernel start | `katsura-12@w59` | `mq-full-12-s0@w59` | `eco-13@w59` |
|---|---:|---:|---:|
| +0 | 0.992 [0.985, 0.994] | 0.988 [0.986, 0.989] | 0.993 [0.992, 0.995] |
| +16 | 0.999 [0.997, 1.006] | 1.000 [0.999, 1.001] | 1.000 [0.995, 1.000] |
| +32 | 1.000 [0.999, 1.006] | 0.999 [0.994, 0.999] | 0.998 [0.993, 1.003] |
| +48 | 1.007 [1.004, 1.015] | 1.013 [1.008, 1.014] | 1.006 [0.998, 1.006] |
| Slowest ÷ fastest | 1.015 | 1.025 | 1.013 |

Instructions are equal to four digits in every arm. `02487dce`'s own kernel sits at +16 and reads
as the +16 arm does, which is the check that the arms measure position and not the patch.

So out of line the exposure is 1.3–2.5% and not 3–5%, and it is still more than a 1.02 guard can
carry on dense MQ. The +0 position is the fastest on all three rows.

## 3. The fix

`start_on_a_64_byte_line!()` in `src/grobner/sigf4/engine.rs` is an `.p2align 6` directive inside
each kernel, on x86-64. The directive raises the alignment of the function's own section to 64
bytes, and it sits after the prologue, so the padding it emits is fixed by the function alone.
Both kernels then start at +0 in every build, which is the fastest position measured. A call runs
at most a few no-ops.

A unit test (`pivot_kernels_start_on_a_64_byte_line`) takes the address of eight instantiations of
the two kernels and asserts each is a multiple of 64. Before the change it found them at +0, +16
and +48.

The issue's other suggestion, `-C llvm-args=-align-loops=64`, was not taken. It is a build flag
for the whole crate, a dependent crate does not inherit `.cargo/config.toml`, and it would move
every other loop in every figure the repository has published.

## 4. Acceptance

The issue asks that three builds of trees that differ outside `eliminate` agree within 1% on
`katsura-12@w59` and `mq-full-12-s0@w59`. The trees are `66549b26`, `0d33ead8` and `02487dce`,
which differ by the 0.4.0 release, a census in the signature engine and a rewrite of the
`m34_matrix` harness. Each was built as it is and with the fix: `4395c20d` is `02487dce` with it,
and the same diff was applied to the other two.

Median cycles (G), six arms interleaved, 7 rounds on Katsura-12 and 3 on the others:

| Tree | `katsura-12@w59` | `mq-full-12-s0@w59` | `eco-13@w59` |
|---|---:|---:|---:|
| `66549b26` with the fix | 13.972 | 93.615 | 41.242 |
| `0d33ead8` with the fix | 13.966 | 93.958 | 41.123 |
| `02487dce` with the fix (`4395c20d`) | 13.957 | 93.820 | 41.277 |
| **Slowest ÷ fastest, fixed** | **1.001** | **1.004** | **1.004** |
| `66549b26` | 13.999 | 94.861 | 41.214 |
| `0d33ead8` | 13.981 | 93.662 | 41.152 |
| `02487dce` | 14.081 | 94.872 | 41.493 |
| Slowest ÷ fastest, as built | 1.007 | 1.013 | 1.008 |

With the fix the three agree within 0.4% on every row, so the bound is met. As built they were
inside 1% on Katsura-12 and outside it on dense MQ-12. `0d33ead8` as built is as fast as the fixed
trees because its `subtract_shared` happens to start at +0 already; the other two start at +0x20
and +0x10.

Against its own unfixed build each tree is 0.987–1.003 in cycles: the fix costs nothing where the
kernel was already well placed and returns about 1% where it was not. Instructions rise by
0.006 G in 50.6 G on Katsura-12, which is the no-ops.

The 0.4% that is left is the size of the round-to-round range of one binary here (±0.3%), so this
read cannot say whether any of it is placement of other code.

## 5. Uncertain

- **The mechanism.** §1 rules causes out and does not name one. If a later kernel is found to be
  slow at +0, the directive is the place to move it, and §2's method is how to read the four
  positions.
- **Only the two field kernels are pinned.** The lane kernels of `src/linalg/lane.rs`, which reduce
  the same rows at 2³¹ − 1, are aligned to 16 bytes as before. The issue's rows at 2³¹ − 1 moved by
  0.96–1.01 between the same commits, and they were not read here.
- **Other code still moves.** 37% of Katsura-12's cycles are outside the two kernels (the monomial
  table, SHA-256 of the digest, formatting), and §4's residual is theirs.
- **One machine.** Every figure is Zen 3. On arm64 the directive is not emitted.
