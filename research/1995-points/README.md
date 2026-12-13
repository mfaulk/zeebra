# #1995 point-attempt replay

[Method and results](../../docs/research/point-attempts.md). Run
`python3 research/1995-points/replay.py` from the repository root. It checks the twelve P rows
against #1807's tables and prints Markdown, including other worker counts and stops.
No binaries rebuilt or timings collected. Inputs are the archived release runs below.

- Threadripper PRO 5995WX, [#1807](../1807-integration/) at `73c40399` and
  [#1804](../1804-z0/) at `610eb940`, locked release m34_matrix, grobx 0.202.1.
  Uses both records.jsonl.gz files and #1804 smoke.jsonl.gz.
- Apple M4 Pro, release m34_matrix, records.jsonl.gz from [#1799](../1799-point-drivers/)
  at `46b66811` and [#1827](../1827-koalabear-seeds/) at `577cd0e2` (existence only).
- Threadripper PRO 5995WX, [#1327](../1327-m36-point/) at `85930476`, release
  m34_matrix with research-sigf4 and external-runners, probe-dev.jsonl.
- The note reads #1156's published medians directly. No individual GF(2) attempts archived there.
