# #2625: M48 A, the standing panel re-read on 0.12.0

The note will be `docs/research/m48-a-panel.md`. The plan is `docs/MILESTONE-PRODUCT-RATE.md` §3 A.

- **Zeebra:** Z0, `8c8b6836a0e582c626f75b365193806cadbd0fe6` (tag `v0.12.0`), `m34_matrix`
  SHA-256 `a4b53f905b4ed8bc9d53fcca1ea6c62343de1758d41ba101945d6bb67dcae387`. It was built by
  `research/2624-baseline/build.sh` and is in the pinned store. No flag is set.
- **Comparands:** M45's pins are unchanged. grobx 0.202.2 `4062aef6` (driver `eba286ec…456d`) and
  msolve 0.12.0 `ee8e27aa` (`dd49faeb…242f`) are still the latest stable releases as of
  2026-12-29. `comparand_arm` is at `559a2b7f`.
- **Rows, command lines, limits:** these are M45's, from `research/2279-panel/plan.py`, which this
  plan imports. It generates nothing.

## Declared before any attempt

`plan.py --list` prints every job. The first session is M45's basis jobs. Every job with a
32-worker cell also gets a `*-s2` job, which reads that cell alone and must run on a different
local day (protocol §7.5 rule 4). This covers the AIR rows (`air-s2`, `air-tall-s2`), which M46
read in one session only. M45's two `air-point` jobs are not re-read: they were that milestone's
package P clause, and they are not the standing panel against grobx, msolve and msolve
`--signature-f4 0`.

The declared estimates total 23,732 s (6.59 h), against the 6.5 h left of A's 8 h after the
baseline cells and the guards. The estimates are M43's child wall. Z0's arm is faster than M43's,
so the true cost should come in under the estimate. Any overrun is drawn from M48's reserve and
recorded here.

No job is submitted before #2590's guard protocol is merged (plan §3 A).
