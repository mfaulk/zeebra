# What the lib test harness's compile memory is made of (#2167)

Records for [the note](../../docs/research/2167-harness-memory.md). Taken at
`1f5c9f301b78cb070f17db4725f460fce79b826d` on 2026-12-24 UTC: Apple M4 Pro,
macOS 15.7.3 arm64, rustc 1.95.0, the `test` profile under CI's settings
(`CARGO_PROFILE_DEV_DEBUG=0`, `CARGO_PROFILE_DEV_CODEGEN_UNITS=64`,
`CARGO_INCREMENTAL=0`), `cargo test --lib --no-run -j4`, with `RUSTFLAGS`
empty (CI's `-C target-cpu=x86-64-v3` does not apply on aarch64, and
`-D warnings` stops this platform on Linux-gated code). Other builds ran
on the machine. Development figures; CI's hosted runner is the read that
counts.

| File | What it is |
|---|---|
| `wrap.sh` | A `RUSTC_WRAPPER` that runs only the harness's rustc under `/usr/bin/time -l` and passes it extra flags. |
| `bisect.py` | Unpacks an archive of the crate into a scratch directory, turns `#[cfg(test)]` off on the `tests` modules of one group, builds, and prints the harness rustc's peak RSS and its instantiation counts (`-Zdump-mono-stats`, with `RUSTC_BOOTSTRAP=1` on the stable compiler). |
| `builds.jsonl` | Its output: 22 builds. `group` is what was disabled; `none` is the tree as it is and `all` every test module. |
| `time-passes.txt` | `-Ztime-passes` lines of one unmodified build. |
| `shapes.py`, `shapes.txt` | The (field, variable count) pairs each engine is compiled for, read from `-Zprint-mono-items=yes`. |

```sh
export HARNESS_SCRATCH=<a directory outside the worktree>
git archive -o "$HARNESS_SCRATCH/tree.tar" HEAD Cargo.toml Cargo.lock build.rs src examples \
    benches tests .cargo README.md docs tools
python3 research/2167-harness-memory/bisect.py 4 none all grobner/external
```

`bisect.py` reads macOS's `/usr/bin/time -l` format; on Linux use
`/usr/bin/time -v` in `wrap.sh` and its `Maximum resident set size` line.
