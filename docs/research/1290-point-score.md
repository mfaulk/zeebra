# Which randomized point routes merit a scored run? (#1290)

**Verdict:** reference. Score points separately and retain the exact default.

**Measured at:** archived development calls at `85930476`, Threadripper PRO 5995WX,
release `m34_matrix`, one worker, concurrent unreserved runs, Monte Carlo seed 1.
This is a replay of [#1327](../../research/1327-m36-point/README.md) against the
[panel](../../research/1333-m36-panel/README.md) at `43eb3ddf`. No new timings.

The owner included P in [M36 §1](../MILESTONE-PROBABILISTIC-SOLVING.md).
Leave its historical result **unmeasured**. The probe has six development inputs,
no untouched inputs, no paired grobx calls and no retained common-verifier evidence.
Later point drivers make a fresh comparison possible. They cannot supply the missing
half of those pairs.

## How much faster would the randomized basis have to be?

The table joins the engines by input ID and checks each input digest against the
catalog. A and M are separate adaptive and Monte Carlo solver calls in seconds.
The model treats each reported hit as accepted and charges M plus A otherwise,
following the
[one-point fallback](../../src/grobner/solve_zero_dimensional.rs). It assumes the
second leg costs the standalone A time and has enough budget to run. The sum is
an estimate. A stopped exact leg still leaves the answer unknown.

| Input | Both report | A | M | Model | Model / A | Required basis speedup |
|---|---|---:|---:|---:|---:|---:|
| eco-12@goldilocks | found | 3.415 | 4.790 | 4.790 | 1.403 | 1.63× |
| eco-12@m31 | found | 2.600 | 4.674 | 4.674 | 1.798 | 2.22× |
| gen-chandrasekhar-h-11@m31 | none | 5.141 | 7.649 | 12.790 | 2.488 | — |
| katsura-12@m31 | stopped | 24.135 | 29.823 | 53.958 | 2.236 | — |
| mq-full-11-s0@m31 | found | 7.364 | 11.081 | 11.081 | 1.505 | 3.09× |
| noon-9@m31 | stopped | 4.737 | 8.563 | 13.300 | 2.808 | — |

Hold the non-basis part of M fixed. If its basis takes G seconds, matching A
leaves at most A − (M − G) for the replacement basis. On MQ the allowance is
1.777 s for a 5.493 s stage. Even halving that stage would miss parity.
On a row that still falls back, any positive first-leg cost already loses
to A under this model. Report the fallback frequency alongside the first-leg time. These single observations screen candidates only.

## Charge each route to the same endpoint

Start at the same public input. Stop after lifting and checking a point against
every original generator in the base field. Charge elapsed wall once, including
setup, discarded work, failed checks, restarts and fallback under one deadline.
Report peak memory for the whole attempt. An exhausted budget or a rejected
candidate gives no evidence of absence. Only an independently justified
exhaustive result can count as a negative.

| Route | Work charged before the final check | Evidence and decision |
|---|---|---|
| Screened F4 on prime fields | Basis, conversion, root search and any exact retry | [M36-H](m36-point-solving.md) and the replay above support opt-in use only. |
| Hybrid guessing plus F4 | Specialize, solve, extract and lift for **every** visited guess, including empty branches. Exhausting k guessed coordinates costs up to qᵏ branches. | [#1041](point-solving-screen.md) found no hybrid win at GF(31). Even one exhaustive coordinate is impractical on the wide primes. A bounded prefix can find a witness. |
| GF(2) crossbred | Boolean Macaulay construction and reduction, chunk evaluation, linear solves and all candidate checks through success or exhaustion | [#1156](gf2-point-solving.md) has a bounded prototype. Against exhaustive enumeration it won only three of six C and zero of six D one-point medians [in the replay](point-attempts.md). Keep its separate 10× gate against the best Zeebra GF(2) configuration at 1 and 16 workers. |
| Wiedemann conversion | Operators, each projection and Krylov sequence, reconstruction, certificate, fallback conversion and root search | [The shape certificate](certified-wiedemann.md) checks reconstructed relations in the quotient and the dimension. Projection is randomized. The accepted shape basis has an exact check. Keep this within adaptive conversion. |
| Tracing across guesses | Learn the first basis, apply and check each replay, rebuild after divergence, then convert and extract on each branch | [#1190](f4-tracing.md) allows an exact certificate or an independent probabilistic output check. #1990 (`round-replay.md`, moved out in #2534) found product savings on related inputs. Transfer across seeds does not establish transfer across guesses or a point-time win. Report cold totals separately from amortized batches. |

## Comparison to run

1. **Freeze the inputs before measuring.** For M36 compatibility use the 52 IDs
   in [panel.json](../../research/1333-m36-panel/panel.json), preserving 36
   development and 16 untouched labels. R1 is Chandrasekhar-H, R2 Katsura and
   Eco, R3 dense MQ and R4 Noon. Use the declared fields and input digests
   unchanged, without adding field equations. Preclassify existence without
   timing. Keep proved negatives in a separate decision table. Record unresolved
   rows and stops as gaps. Require positive coverage in every regime. The three
   reported hits above are development smoke tests only.
2. **Separate the baselines.** M36 specifies unmodified grobx 0.155.1 default
   at one worker plus extraction. Use the native lex route with default
   random tests and freeze the invocation. Parse its reduced basis into
   `solve_from_lex_basis` and verify the lifted point on the original input.
   Charge basis output, parsing, conversion if needed, base-field roots, back-substitution, reconstruction and the common
   check. If the required output is unavailable, leave that cell unmeasured.
   A forced lex route chosen after timing would change the comparison.
   For [#1188's controlled experiment](lex-route-selection.md), run both lex
   routes and use the shared Zeebra extractor. Label that comparison separately.
3. **Use the existing end-to-end driver for a contemporary control.** The
   [#1799 pipeline](comparand-point-drivers.md) runs grobx 0.202.1 with
   `order=lex mode=raw exact_reduction=true`, FLINT roots and triangular
   back-substitution. Compare its `total_ns` through verification. The solve
   stage already includes internal stages. The five public confirmation IDs in
   [M42 §13.3](../MILESTONE-SOLVING-AT-SCALE.md) are useful regression cases.
   The grobx baselines at eight workers were `pt-poseidon2-rf2-rp2-s1@goldilocks`,
   `pt-poseidon2-rf2-rp3-s3@koalabear` and `mq-dense-20-s1020@gf31`.
   The controls `mq-dense-16-s16@babybear` and `mq-dense-18-s18@goldilocks`
   used Zeebra Z0. None of those ratios belongs in M36 P.
4. **Apply the declared gates.** Report Zeebra at 1 and 16 workers separately
   against the one-worker M36 arm. Use publication-mode paired medians and
   bootstrap intervals, three pairs over 60 s and five otherwise, adding pairs
   at ambiguous gates. Require both arms to complete, geometric mean Zeebra /
   grobx ≤ 1.00, upper 95% bound ≤ 1.05 and every row ≤ 1.10. For default
   adoption require randomized / exact ≤ 1.00 on every panel row and ≤ 1.10 on
   controls, with every returned point verified. Keep [M36 §6](../MILESTONE-PROBABILISTIC-SOLVING.md)
   basis bounds and three-seed digest checks separate from point acceptance.
   The probabilistic Zeebra basis must match the exact digest at three seeds
   with whole-call error bounded by 2⁻³² on 64-bit fields and 2⁻³⁰ on m31.
   State explicitly that the grobx default gives no corresponding bound.
   GF(2), GF(31) and warm trace reuse stay outside M36.
5. **Keep failures visible.** Follow [#1995](point-attempts.md) for the scheduled
   roster, verified success fraction, unknown reasons, negative decision times
   and PAR-2 and PAR-10. A successful-only median cannot rescue a missed row.
   Repeating a clock at one seed supplies no new independent success trials.

## Replay

From the repository root, run the following with Python 3. It checks the roster,
prints the table inputs and derives the basis-only speedup using unrounded clocks.
Run `python3 research/1995-points/replay.py` to check the later baselines.

```python
from collections import Counter, defaultdict
import json
from pathlib import Path

root = Path("research")
panel = root / "1333-m36-panel"
rows = json.loads((panel / "panel.json").read_text())["rows"]
split = {r["id"]: r["split"] for r in rows}
assert len(split) == len(rows) == 52
assert Counter(split.values()) == {"development": 36, "untouched": 16}
digests = json.loads((panel / "catalog-digests.json").read_text())["records"]
runs = defaultdict(dict)
for line in (root / "1327-m36-point/probe-dev.jsonl").read_text().splitlines():
    r = json.loads(line)
    key, arm = r["id"], r["engine"]
    assert split[key] == "development" and digests[key] == r["digest"]
    assert r["workers"] == 1 and r["task"] == "point" and arm not in runs[key]
    runs[key][arm] = r
assert len(runs) == 6
for key, pair in sorted(runs.items()):
    assert set(pair) == {"adaptive", "mc"}
    a, b = pair["adaptive"], pair["mc"]
    assert (a["status"], a.get("point")) == (b["status"], b.get("point"))
    exact, trial = a["call_ns"] / 1e9, b["call_ns"] / 1e9
    report = b.get("point") or b["status"]
    model = trial if report == "found" else trial + exact
    print(key, report, *(f"{x:.3f}" for x in (exact, trial, model, model / exact)))
    if report == "found":
        basis = b["grevlex_ns"] / 1e9
        allowance = exact - (trial - basis)
        print("basis speedup", f"{basis / allowance:.2f}" if allowance > 0 else "impossible")
```
