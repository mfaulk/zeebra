# #2426: specialization certificates for the Kudo–Yokoyama criterion

**Measured at:** `7cb620db` — the binary was built from that commit's `examples/specialization_certificate.rs`
and `src/grobner/specialization_certificate.rs` before the commit's lint-only rewrites of the module
(a `while let`, three closures, a message formatter), which change no behaviour.

The note is
[`docs/research/2426-specialization-certificates.md`](../../docs/research/2426-specialization-certificates.md).
**The verdicts are the result**: a certificate checks or it does not, and the checker's report
says which step failed. Every wall time and RSS in `runs.jsonl` is a **development figure** on a
shared macOS laptop (14 cores, 48 GB, other agents building), kept to say what a cell costs,
not to be compared with anything.

## What is here

| Path | What |
|---|---|
| `paper/kudo-yokoyama-m08.json` … `m16.json` | the nine systems of Proposition 3.9 (type `(8; 2^m)` over `F_31`), transcribed from the authors' `examples.m` by `paper_examples.py` and checked term by term against their `equations/*.txt`; `system-file-v1` |
| `paper_examples.py` | the transcription (`convert`) and the hash listing (`check`) |
| `campaign.py` | runs `produce`, then `check --route both --f4 --msolve`, per cell, under a wall and RSS limit; appends `runs.jsonl`; `summarize` and `coverage` print the note's tables |
| `certificates/<cell>.json.gz` | the certificate each cell produced (`gunzip -k` before `check`), where the gzip is under 1 MiB; the others are recorded by size and SHA-256 in `runs.jsonl` and are reproducible from the cell name |
| `reports/<cell>.json` | the checker's report, `specialization-certificate-report-v1`: every step's outcome, the Hilbert function, the Fröberg series, the S-pair counts, the initial ideal's generator counts, and the F4 and msolve comparisons |
| `logs/<cell>.{produce,check}.log` | stdout and stderr of each process |
| `runs.jsonl` | one `specialization-certificate-run-v1` line per cell: the commands, exit statuses, stops, development wall times, peak RSS, the certificate's size and SHA-256, and the report's verdict fields |

Cell names: `paper:m08` … `paper:m16`; `mq:FIELD:n:seed` is `benchmark_systems::homogeneous_mq`
(the #2479 corpus row `mq-homogeneous-n-sSEED`); `forms:FIELD:n:d1-…-dm:seed` is
`specialization_certificate::random_forms`. Fields: `gf31`, `gf32003`, `gf65537`, `m31`
(`2^31 − 1`).

## What was run

Binary: `cargo build --release --example specialization_certificate` with
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`; msolve 0.12.0 at
`/opt/homebrew/bin/msolve`.

```bash
BIN=$CARGO_TARGET_DIR/release/examples/specialization_certificate
python3 campaign.py paper --example $BIN --msolve /opt/homebrew/bin/msolve
python3 campaign.py new --example $BIN --msolve /opt/homebrew/bin/msolve --cells \
  mq:gf31:6:0,mq:gf31:7:0,mq:gf31:8:0,mq:gf31:9:0,mq:m31:6:0,mq:m31:7:0,mq:m31:8:0,mq:m31:9:0,\
forms:gf31:4:3-3-3-3:0,forms:m31:4:3-3-3-3:0,forms:gf31:4:4-4-4-4:0,forms:gf31:4:3-3-3-4:0,\
forms:gf31:5:3-3-3-3-3:0,forms:gf31:8:2-2-2-2-2-2-2-2-2-2-2-2-2-2-2-2-2:0,\
forms:gf31:8:2-2-2-2-2-2-2-2-2-2-2-2-2-2-2-2-2-2-2-2:0,forms:gf31:9:2-2-2-2-2-2-2-2-2-2:0,\
forms:gf31:9:2-2-2-2-2-2-2-2-2-2-2-2:0,forms:gf31:10:2-2-2-2-2-2-2-2-2-2-2:0,\
forms:gf31:10:2-2-2-2-2-2-2-2-2-2-2-2-2-2-2:0
python3 campaign.py new --example $BIN --msolve /opt/homebrew/bin/msolve --cells \
  forms:gf31:4:3-3-3-3:1,forms:gf31:4:3-3-3-3:2,forms:gf31:4:3-3-3-3:3,forms:gf31:5:2-2-2-2-2:0,\
forms:gf31:5:2-2-2-2-2-2:0,forms:gf31:6:2-2-2-2-2-2-2:0,forms:gf31:7:2-2-2-2-2-2-2-2:0
python3 campaign.py new --example $BIN --msolve /opt/homebrew/bin/msolve --cells \
  mq:gf32003:6:0,mq:gf32003:7:0,mq:gf32003:9:0,forms:gf32003:4:3-3-3-3:0,forms:gf32003:4:4-4-4-4:0,\
forms:gf32003:5:3-3-3-3-3:0,forms:m31:4:4-4-4-4:0,forms:m31:5:3-3-3-3-3:0,forms:gf65537:4:3-3-3-3:0,\
forms:gf65537:6:2-2-2-2-2-2:0
python3 campaign.py new --example $BIN --msolve /opt/homebrew/bin/msolve --cells \
  forms:gf31:6:3-3-3-3-3-3:0,mq:gf31:10:0,mq:gf31:11:0
```

The first `new` campaign was launched with `forms:gf31:12:2^13`, `mq:m31:10:0` and
`mq:gf31:12:0` queued as well. It was stopped by hand while `produce` on `(12; 2^13)` was ten
minutes in at 0.9 GB, to keep the session inside its time, and relaunched with the three cells
above; the abandoned cell has no record, and `mq:m31:10:0` and `mq:gf31:12:0` were not run.

Two certificates whose gzip exceeds 1 MiB were produced, checked and then deleted
(`mq-homogeneous-8-s0-m31`, `forms-10-d2^11-s0-gf31`); their rows carry `certificate_committed:
false` and the SHA-256 of the uncompressed certificate.

## Per cell (`campaign.py summarize`)

| cell | status | basis | max deg | dim R/I | Fröberg series | WRL | S-polys to 0 | F4 agrees | msolve agrees | produce s | check s |
|---|---|---:|---:|---:|---|---|---|---|---|---:|---:|
| paper:m08 | certifies | 128 | 9 | 256 | True | True | True (4357 pairs, D0=9) | True | True | 5.9 | 3.8 |
| paper:m09 | certifies | 97 | 5 | 126 | True | True | True (423 pairs, D0=5) | True | True | 0.4 | 0.4 |
| paper:m10 | certifies | 84 | 5 | 90 | True | True | True (638 pairs, D0=5) | True | True | 0.4 | 0.2 |
| paper:m11 | certifies | 74 | 4 | 66 | True | True | True (210 pairs, D0=4) | True | True | 0.2 | 0.2 |
| paper:m12 | certifies | 64 | 4 | 57 | True | True | True (250 pairs, D0=4) | True | True | 0.2 | 0.2 |
| paper:m13 | certifies | 61 | 4 | 48 | True | True | True (297 pairs, D0=4) | True | True | 0.2 | 0.2 |
| paper:m14 | certifies | 58 | 4 | 39 | True | True | True (357 pairs, D0=4) | True | True | 0.2 | 0.2 |
| paper:m15 | certifies | 55 | 3 | 30 | True | True | True (50 pairs, D0=3) | True | True | 0.2 | 0.2 |
| paper:m16 | certifies | 53 | 3 | 29 | True | True | True (55 pairs, D0=3) | True | True | 0.2 | 0.2 |
| mq:gf31:6:0 | certifies | 39 | 7 | 64 | True | True | True (361 pairs, D0=7) | True | True | 0.2 | 0.2 |
| mq:gf31:7:0 | certifies | 67 | 8 | 128 | True | True | True (1152 pairs, D0=8) | True | True | 0.4 | 0.2 |
| mq:gf31:8:0 | certifies | 128 | 9 | 256 | True | True | True (4357 pairs, D0=9) | True | True | 5.5 | 3.8 |
| mq:gf31:9:0 | certifies | 223 | 10 | 512 | True | True | True (14197 pairs, D0=10) | True | True | 74.6 | 54.4 |
| mq:m31:6:0 | certifies | 39 | 7 | 64 | True | True | True (361 pairs, D0=7) | True | True | 0.2 | 0.2 |
| mq:m31:7:0 | certifies | 67 | 8 | 128 | True | True | True (1152 pairs, D0=8) | True | True | 0.4 | 0.4 |
| mq:m31:8:0 | certifies | 128 | 9 | 256 | True | True | True (4357 pairs, D0=9) | True | True | 5.4 | 4.2 |
| mq:m31:9:0 | certifies | 223 | 10 | 512 | True | True | True (14197 pairs, D0=10) | True | True | 74.6 | 57.3 |
| forms:gf31:4:3-3-3-3:0 | does not certify | 28 | 8 | 81 | True | False | True (227 pairs, D0=9) | True | True | 0.2 | 0.2 |
| forms:m31:4:3-3-3-3:0 | certifies | 29 | 9 | 81 | True | True | True (230 pairs, D0=9) | True | True | 0.2 | 0.2 |
| forms:gf31:4:4-4-4-4:0 | certifies | 60 | 13 | 256 | True | True | True (1082 pairs, D0=13) | True | True | 0.2 | 0.2 |
| forms:gf31:4:3-3-3-4:0 | certifies | 33 | 10 | 108 | True | True | True (304 pairs, D0=10) | True | True | 0.2 | 0.2 |
| forms:gf31:5:3-3-3-3-3:0 | certifies | 76 | 11 | 243 | True | True | True (1744 pairs, D0=11) | True | True | 0.6 | 0.4 |
| forms:gf31:8:2-2-2-2-2-2-2-2-2-2-2-2-2-2-2-2-2:0 | certifies | 51 | 3 | 28 | True | True | True (61 pairs, D0=3) | True | True | 0.2 | 0.2 |
| forms:gf31:8:2-2-2-2-2-2-2-2-2-2-2-2-2-2-2-2-2-2-2-2:0 | certifies | 45 | 3 | 25 | True | True | True (85 pairs, D0=3) | True | True | 0.2 | 0.2 |
| forms:gf31:9:2-2-2-2-2-2-2-2-2-2:0 | certifies | 174 | 6 | 252 | True | True | True (2119 pairs, D0=6) | True | True | 6.4 | 3.9 |
| forms:gf31:9:2-2-2-2-2-2-2-2-2-2-2-2:0 | certifies | 121 | 5 | 121 | True | True | True (1110 pairs, D0=5) | True | True | 1.4 | 0.6 |
| forms:gf31:10:2-2-2-2-2-2-2-2-2-2-2:0 | certifies | 305 | 6 | 462 | True | True | True (3040 pairs, D0=6) | True | True | 35.0 | 21.8 |
| forms:gf31:10:2-2-2-2-2-2-2-2-2-2-2-2-2-2-2:0 | certifies | 155 | 4 | 121 | True | True | True (413 pairs, D0=4) | True | True | 1.5 | 0.4 |
| forms:gf31:4:3-3-3-3:1 | certifies | 29 | 9 | 81 | True | True | True (230 pairs, D0=9) | True | True | 0.2 | 0.2 |
| forms:gf31:4:3-3-3-3:2 | certifies | 29 | 9 | 81 | True | True | True (230 pairs, D0=9) | True | True | 0.2 | 0.2 |
| forms:gf31:4:3-3-3-3:3 | certifies | 29 | 9 | 81 | True | True | True (230 pairs, D0=9) | True | True | 0.2 | 0.2 |
| forms:gf31:5:2-2-2-2-2:0 | certifies | 21 | 6 | 32 | True | True | True (97 pairs, D0=6) | True | True | 0.2 | 0.2 |
| forms:gf31:5:2-2-2-2-2-2:0 | certifies | 19 | 4 | 20 | True | True | True (46 pairs, D0=4) | True | True | 0.2 | 0.2 |
| forms:gf31:6:2-2-2-2-2-2-2:0 | certifies | 32 | 4 | 35 | True | True | True (67 pairs, D0=4) | True | True | 0.2 | 0.2 |
| forms:gf31:7:2-2-2-2-2-2-2-2:0 | certifies | 58 | 5 | 70 | True | True | True (315 pairs, D0=5) | True | True | 0.2 | 0.2 |
| mq:gf32003:6:0 | certifies | 39 | 7 | 64 | True | True | True (361 pairs, D0=7) | True | True | 0.2 | 0.2 |
| mq:gf32003:7:0 | certifies | 67 | 8 | 128 | True | True | True (1152 pairs, D0=8) | True | True | 0.4 | 0.4 |
| mq:gf32003:9:0 | certifies | 223 | 10 | 512 | True | True | True (14197 pairs, D0=10) | True | True | 75.1 | 59.3 |
| forms:gf32003:4:3-3-3-3:0 | certifies | 29 | 9 | 81 | True | True | True (230 pairs, D0=9) | True | True | 0.2 | 0.2 |
| forms:gf32003:4:4-4-4-4:0 | certifies | 60 | 13 | 256 | True | True | True (1082 pairs, D0=13) | True | True | 0.2 | 0.2 |
| forms:gf32003:5:3-3-3-3-3:0 | certifies | 76 | 11 | 243 | True | True | True (1744 pairs, D0=11) | True | True | 0.6 | 0.4 |
| forms:m31:4:4-4-4-4:0 | certifies | 60 | 13 | 256 | True | True | True (1082 pairs, D0=13) | True | True | 0.2 | 0.2 |
| forms:m31:5:3-3-3-3-3:0 | certifies | 76 | 11 | 243 | True | True | True (1744 pairs, D0=11) | True | True | 0.6 | 0.4 |
| forms:gf65537:4:3-3-3-3:0 | certifies | 29 | 9 | 81 | True | True | True (230 pairs, D0=9) | True | True | 0.2 | 0.2 |
| forms:gf65537:6:2-2-2-2-2-2:0 | certifies | 39 | 7 | 64 | True | True | True (361 pairs, D0=7) | True | True | 0.2 | 0.2 |
| forms:gf31:6:3-3-3-3-3-3:0 | certifies | 205 | 13 | 729 | True | True | True (13345 pairs, D0=13) | True | True | 41.8 | 28.6 |
| mq:gf31:10:0 | certifies | 426 | 11 | 1024 | True | True | True (53667 pairs, D0=11) | True | True | 1230.7 | 1013.5 |
| mq:gf31:11:0 | stopped: wall 3600 s over 3600 s |  |  |  |  |  |  |  |  | 3600.1 | 0.0 |
