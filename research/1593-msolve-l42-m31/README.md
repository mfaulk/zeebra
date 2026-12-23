# #1593: msolve `-l 42` at 2³¹ − 1 under a Park–Miller `rand()`

The note is [`docs/research/msolve-l42-mersenne31.md`](../../docs/research/msolve-l42-mersenne31.md).
Nothing here is a measurement: every output is an answer, a count or a yes/no.

| File | What |
|---|---|
| `reproducer.ms` | three generators at 2³¹ − 1 whose `-l 42` answer is a curve where the ideal is two points |
| `randseq.c` | whether this libc's `rand()` is r′ = 16807·r mod 2³¹ − 1, over 100,000 draws and two seeds |
| `goodrand.c` | a `rand()` that is not that generator, to interpose under an unmodified msolve |
| `parkmiller.c` | the opposite: a `rand()` that is that generator, to reproduce the defect on a glibc host (note §9, msolve 0.12.0) |
| `study.py` | `rows`: `-l 42` and `-l 44` against `-l 2` per input, with Singular's reading of `-l 42`'s output; `primes`: the same comparison across characteristics |
| `exposure.py` | every committed `msolve-prob-42` answer digest against the other arms' on the same row |

```sh
D=research/1593-msolve-l42-m31
cc -O1 -o randseq $D/randseq.c && ./randseq
cc -O1 -dynamiclib -o goodrand.dylib $D/goodrand.c        # Linux: -shared -fPIC, and LD_PRELOAD
python3 $D/study.py rows --msolve "$(command -v msolve)" --singular "$(command -v Singular)" \
    --preload goodrand.dylib $D/reproducer.ms <smoke>/m31/*/in.ms
python3 $D/study.py primes --msolve "$(command -v msolve)" $D/reproducer.ms 2147483647 2147483629
python3 $D/exposure.py
```

`<smoke>` is the directory `research/1351-small-prime-panel/panel.py smoke --out` writes. `rows`
exits 1 when `-l 42` differs from `-l 2` on any input, and `exposure.py` when a committed `-l 42`
answer differs from another arm's.
