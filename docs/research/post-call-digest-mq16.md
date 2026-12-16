# The runner's post-call digest on dense MQ-16: resident against streamed (#2133)

**Verdict:** adopted. On `mq-full-16-s0@m31` at 32 workers, `--digest streamed` gives the same
`basis_sha256` as `--digest resident` (and as M43 F's record), sets no peak above its call's
(150.8 GiB), and cuts the post-call wall from 892 s to 192 s. The resident digest added
24.2 GiB above the call peak. `streamed` is now `m34_matrix`'s default.
**Measured at:** Zeebra `55b1c9258100947ea61558215334660de6e9cae0`, `--release`, `m34_matrix`
SHA-256 `a913e2ef…c127`. Threadripper PRO 5995WX, no reservation, `taskset -c 32-63`, load
average 20–70: dev figures. Clocks are not timing records; the peaks are the subject.
**Records:** [`research/2133-post-call/`](../../research/2133-post-call/README.md).
**Issue:** #2133 (M44 F); the streamed digest is #2152 (PR #2173).

## 1. What was run

M43 F's frontier argv (`research/1910-frontier/jobs/022eaf819dce.json`) on
`mq-full-16-s0@m31`, 32 workers, once per `--digest` mode, sequentially. The fields are the ones
`docs/guide/benchmarking.md`, *After the call*, defines.

| Field | resident | streamed |
|---|---:|---:|
| `status`, `basis_elements` | complete, 18,771 | complete, 18,771 |
| `basis_sha256` | `be994dc7…f884` | `be994dc7…f884` |
| `call_ns` | 2,144 s | 2,022 s |
| `call_peak_rss_bytes` | 150.3 GiB | 150.8 GiB |
| `digest_ns` | 873.0 s | 178.0 s |
| `digest_peak_rss_bytes` = `peak_rss_bytes` | 174.5 GiB | 150.8 GiB |
| `digest_scratch_bytes` | null | 0.66 GiB |
| `teardown_ns` | 18.6 s | 14.1 s |
| `post_call_ns` | 891.7 s | 192.1 s |

The digest equals the one M43 F recorded for this row (`research/1910-frontier/records.jsonl.gz`),
and both runs' peaks match F's record of it: `call_peak_rss_bytes` 150.4 GiB, and
`peak_rss_bytes` 174.5 GiB, which F's record also carries as `solver_peak_rss_bytes` (its table's
174.9 GiB is the runner's `peak_bytes`). F's published peak for this row was the resident
digest's, not the solver's; the solver's was 150.4 GiB.

## 2. Reading

- **Solver and process peaks are now one figure on this row.** Under `streamed` the process
  peak is the call peak; the digest held 0.66 GiB of scratch, inside the call's high-water mark.
  Under `resident` the rendered texts put the process 24.2 GiB above the call.
- **Post-call time is bounded.** 192 s remains, almost all in the digest. The SHA-256 over the
  basis text is one serial stream in both modes (`benchmarking.md`), so this is its floor on this
  output, not a stall. The call clocks differ by 6 % between the runs, which is box load, not
  the digest.
- **Not run:** `mq-full-16-s0@goldilocks`. Its frontier call was 2,168 s on reserved CCDs; under
  this box's load it would have run well past the hour a dev run was allowed. The digest code is
  field-independent past the element texts, and the unit tests hold the two modes equal on
  generated, empty, deep-tie and large bases.

## 3. What changed

`m34_matrix`'s default is `--digest streamed`; `--digest resident` keeps the old digest. A
campaign that reads `peak_rss_bytes` now reads the solver's peak on rows like this one, and
`call_peak_rss_bytes` stays the field to cite for the solver alone.
