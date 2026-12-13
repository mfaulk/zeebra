# GamBa eligibility for a Monte Carlo F4 comparison

**Verdict:** rejected. Keep the MinRank inputs. The available terms do not establish
no-cost use of the solver binary for a published comparison.

**Measured at:** no measurement. For #2008 in #2000, reviewed on 2026-12-12 at
[GamBa v0.3](https://github.com/gblanco92/gamba/tree/f18c2db3a288f20f63f752b44e0171cf1cb86163).
No executable was installed or run.

## Evidence by artifact

- **Public source.** The [licensing statement](https://github.com/gblanco92/gamba/blob/f18c2db3a288f20f63f752b44e0171cf1cb86163/README.md#licensing)
  names the public source and links the [GPLv3 text](https://github.com/gblanco92/gamba/blob/f18c2db3a288f20f63f752b44e0171cf1cb86163/LICENSE.md).
  The [build warning](https://github.com/gblanco92/gamba/blob/f18c2db3a288f20f63f752b44e0171cf1cb86163/README.md#gamba)
  says the published tree lacks parts needed to build the solver. A source checkout
  alone cannot reproduce the executable.
- **Binary.** The warning invites readers to try binaries. The
  [release notes](https://github.com/gblanco92/gamba/releases/tag/v0.3) announce
  AVX512 and macOS builds. Neither states terms for running the complete binary
  at no charge and publishing independent benchmark results. The
  [release metadata](https://api.github.com/repos/gblanco92/gamba/releases/tags/v0.3)
  listed no attached binary assets at review, so it supplied no executable digest
  or accompanying terms to check. This leaves eligibility unresolved under the
  [comparison rules](https://github.com/mfaulk/zeebra/issues/2000). It does not
  establish a fee or a prohibition.
- **Inputs.** The [public examples](https://github.com/gblanco92/gamba/tree/f18c2db3a288f20f63f752b44e0171cf1cb86163/examples)
  at this same revision supply the GF(32003) systems in the
  [fixture admission record](minrank-fixtures.md). Keep its GPL-3.0 provenance,
  external acquisition and exposure labels. The README gives no separate fixture
  grant. Keep the equations outside the MIT crate under the
  [external provenance policy](external-provenance-policy.md).

## Consequence

Skip a P620 run and draw no ranking from upstream timings. For probabilistic
comparisons use the [Groebner.jl and msolve arms](https://github.com/mfaulk/zeebra/issues/1335)
only where the complete candidate basis can be checked independently. Reopen
qualification when a reproducible build or identifiable binary comes with terms
that cover both no-cost benchmarking and publication.
