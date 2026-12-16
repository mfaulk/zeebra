# 2133-post-call: the runner's digest on dense MQ-16 over 2³¹ − 1

Two `m34_matrix` replies on `mq-full-16-s0@m31`, one per `--digest` mode, reported in
[`docs/research/post-call-digest-mq16.md`](../../docs/research/post-call-digest-mq16.md) (#2133).

- **Commit:** `55b1c9258100947ea61558215334660de6e9cae0` (`origin/main`), `--release`
  (thin LTO, `CARGO_INCREMENTAL=0`), `m34_matrix` SHA-256 `a913e2ef…c127`.
- **Machine:** Threadripper PRO 5995WX, 502 GB, no CCD reservation; each run `taskset -c 32-63`
  (32 physical cores) beside other agents' work, load average 20–70. Dev figures: the clocks are
  not timing records, the memory figures are the subject.
- **Input:** `python3 tools/campaign_manifest.py catalog --bin <examples> --row mq-full-16-s0@m31`,
  identity checked against `research/1442-campaign/manifest.json`.
- **argv:** M43 F's frontier argv (`research/1910-frontier/jobs/022eaf819dce.json`) at 32 workers,
  plus `--digest resident` or `--digest streamed`; [`run.sh`](run.sh) is the exact script, with
  `tools/rss-guard.sh` at 200 GiB. The runs were sequential, resident first.

| File | What |
|---|---|
| `m31-resident.json` | the reply under `--digest resident` |
| `m31-streamed.json` | the reply under `--digest streamed` |
| `run.sh` | the launcher |
