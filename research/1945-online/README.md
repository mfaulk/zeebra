# Online selection controls (#1945)

Run `python3 research/1945-online/replay.py` from the repository root. This is a Python
replay at `1dea6fe0` plus the scripts in this change. It starts no solver. See
[the protocol and results](../../docs/research/online-dispatch.md).
The source directories retain the attempt files, commands, build profiles and machine details.

| Read | Records | Zeebra build and host |
|---|---|---|
| Panel and guards | [#1805](../1805-r-adoption/README.md) | `8d7c24db` panel, also `91b9929f` guard rechecks, release, Threadripper PRO 5995WX |
| Held-out KS, support minors and bilinear | [#1850](../1850-minrank-dispatch/README.md) | `9f8ad204`, `48e433b8`, release, Apple M4 Pro |
| Held-out sparse | [#1858](../1858-sparse-bilinear/README.md) | `22865608`, release, Apple M4 Pro |
| Held-out Poseidon2 | #1878 (`research/1878-poseidon2-koalabear/`, moved out in #2534) | `72ddad04`, release with research-sigf4, Apple M4 Pro |
| Chain 1 cross-check | [#1855](../1855-grobx-air-chain/README.md) | `28f72318`, release with research-sigf4, 5995WX |
| Frontier and later reads | [M43 R](../1878-frontier-routes/README.md) | `1a72874b`, `c3ba4448`, release with research-sigf4, 5995WX |

Only the original panel jobs and the separate Poseidon2 pairs enter the historical control.
The two bilinear instruments store basis agreement flags. The other reads use basis digests.
The #1858 file has two failed process markers. Its partial groups stay visible, and a wholly
absent group supplies no observation. The frontier instrument reused repetition IDs after a
manual stop on `bilinear-7x7-s3-m17-d150`. Use only the restart on that row, never splice
the two budgets. The later AIR read lacks forced signature. Its reference is F4 alone.
