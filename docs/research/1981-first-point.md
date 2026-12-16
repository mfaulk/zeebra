# First-point orchestration under a shared wall budget (#1981)

**Verdict:** pending the held-out comparison on the bench host.

Implementation at `20b2fe6181e3403d295488db504f0b6a5e04362e`.
The [guide](../guide/solving-systems.md#seeking-one-point-under-a-wall-budget)
shows the opt-in entry point. Existing solver defaults are unchanged.

## What the report establishes

The propagation and fill-gated projection attempts can establish a point.
A negative result from either is inconclusive for dispatch. The final route
starts from the original generators and can distinguish the unit ideal from
a finite system with no base-field point. Exhausting time anywhere, including
during root search, cannot establish either certificate.

The initial allowance per probe is one fiftieth of the system budget. This is
a tuning choice. Polling between operations can overshoot, so the allowance
does not imply a bound on regret. A strict wall cutoff needs isolation.

## Adoption test

Compare total elapsed time through verification against the same strategy
with both probes disabled. Hold out entire families under #1995. Include
both Poseidon2 fields, dense controls, both AIR chains, planted MQ over
GF(31), MinRank at d=3 and q=8, and the no-point seeds. Require at most
1.05 times baseline time on every P row and a twofold win on one family.
Count failed probes and overruns. No speedup is claimed here.
