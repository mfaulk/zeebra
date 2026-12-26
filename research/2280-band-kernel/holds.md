# Lock holds (bench-hours)

Both holds were exclusive (`ZEEBRA_BENCH_RESERVE_EXCLUSIVE=1 tools/bench-reserve.sh run k-2280 8-39
hold.sh`); the times are `~/.zeebra/benchlock.log`'s `START` and `END`, UTC, 2026-12-25.

| Hold | Start | End | Seconds | What ran |
|---|---|---|--:|---|
| 1 | 18:43:59 | 20:04:16 | 4,817 | a build that failed to compile (10 s) and the build of `f9e3459f` (827 s); 8×8 with `perf` and the trace writer (854 s); 9×9 to 601 s of degree 10's elimination, the same (1,393 s); the replays of `replay.sh` and `scaling.sh` (1,343 s) |
| 2 | 20:21:04 | 21:59:34 | 5,910 | the build of `2d4b8e75` (827 s); `replay2.sh` (389 s); the 8×8 pair (1,654 s); the 9×9 pair, each arm to 700 s of degree 10's elimination (2,975 s) |
| | | | **10,727** | **2.98 bench-hours** of the 5.0 allowed |

No `bench-job` job was staged and no scored read was taken.
