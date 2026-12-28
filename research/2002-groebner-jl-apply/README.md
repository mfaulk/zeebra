# Groebner.jl learn/apply against N cold solves (#2002)

Findings: [`docs/research/2002-groebner-jl-apply.md`](../../docs/research/2002-groebner-jl-apply.md).

- `driver.jl`: one persistent Julia process per fixture. It times package load, JIT on a proxy,
  warm cold solves on three routes, `groebner_learn`, single `groebner_apply!`, batched apply, and
  a certificate of each apply output. It checks every basis against a cold deterministic solve of
  the same destination. Derived from `tools/external/groebner-jl-m36.jl`.
- `harness.py run`: writes the fixture streams, runs the driver, and adds the parent's view
  (process wall, startup, wait4 peak RSS, command, environment, commit). It also compares msolve
  0.12.0 digests on the source and three destinations when p < 2^31. `harness.py summarize` prints
  the tables by N.
- `test_harness.py`: fixture, totals and digest tests. A live run on the cancellation fixture
  runs only when `julia` and `JULIA_DEPOT_PATH` are set.
- `laptop/`: the development read. One `<fixture>.jsonl.gz` per fixture, `summary.md`.

## Laptop read

Run on macOS arm64 (Apple M4 Pro, 14 cores, 48 GB) on 2026-12-28 at `36794305`, the `commit` in
every record. Their `dirty: true` is a false positive: at that commit the flag also counted the run's
own untracked outputs, and no tracked file changed during the run (fixed in the next commit). An
earlier run at `ce8d260a` was discarded and not kept. It held every reference basis in memory, which
put the KoalaBear N = 1,000 process at 25 GB peak RSS; `36794305` keeps digests instead. Julia
1.11.7, Groebner.jl 0.10.11 and msolve 0.12.0 come from the prefix (`tools/external/env.sh`), run
at `-t1` with one BLAS thread. There was no pinning, no clock control and
no benchmark lock, and another agent was compiling at the same time. These are development figures.

```sh
. tools/external/env.sh
python3 -B research/2002-groebner-jl-apply/test_harness.py
python3 -B research/2002-groebner-jl-apply/harness.py run --plan laptop --out research/2002-groebner-jl-apply/laptop
python3 -B research/2002-groebner-jl-apply/harness.py summarize research/2002-groebner-jl-apply/laptop/*.jsonl.gz
```

## Bench-host read (P620, not yet taken)

The `bench` plan has the same fixtures at N = 1000, except Goldilocks and RP3, which stop at 100.
Run it unchanged under a reservation. Pin the harness process, since the Julia child and msolve
inherit its affinity:

```sh
. tools/external/env.sh
export ZEEBRA_MACHINE=p620
python3 -B research/2002-groebner-jl-apply/test_harness.py
tools/benchlock.sh 2002-groebner-jl taskset -c <one reserved core> \
    python3 -B research/2002-groebner-jl-apply/harness.py run --plan bench \
    --out research/2002-groebner-jl-apply/p620
python3 -B research/2002-groebner-jl-apply/harness.py summarize research/2002-groebner-jl-apply/p620/*.jsonl.gz \
    > research/2002-groebner-jl-apply/p620/summary.md
```

On Linux, `child_maxrss_raw` is in KiB. On macOS it is in bytes. The driver's own `maxrss` is in
bytes on both. To rerun one fixture, use `--fixtures <name>`.
