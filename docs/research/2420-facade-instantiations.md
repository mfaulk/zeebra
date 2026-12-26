# Where the ring façade's jobs are compiled: the Python wheel's 46% (#2420)

**Verdict:** adopted, for optimized builds only. Every method of
`runtime_ring::PolynomialRing`, `RingElement` and `RingIdeal` is `#[inline]` when
`debug_assertions` is off. The Python wheel goes from 43.8 MB back to 30.5 MB, 0.6 MB above
what it was before the ring objects, and its release build from 615 s to 434 s. Inline in
every build was tried first and withdrawn: it made each doctest that takes an ideal compile
the engines itself, and the CI runner did not survive that.

**Measured at:** `f62f3400` against `fec46958` (`main`, the ring objects of #2396) and
`e5a874fa` (before them), 2026-12-26 UTC. Apple M4 Pro, macOS 15.7.3 arm64, rustc 1.95.0, six
jobs, unpinned, other work on the machine: development figures. `f62f3400`, tagged
`measured/2420-facade-inline`, has the attribute in every build. The change as adopted is
`f27e406c` (`measured/2420-facade-inline-optimized`): its release wheel was read again and its
library is the same 114,450,448 bytes, built in 434 s with a 10.0 GiB peak.

## What grew

#2396 gave the Python package ring objects, built on the library's `PolynomialRing` behind the
`runtime-ring` feature. The package already ran jobs of its own through the same dispatch, for
its string functions, at the same 54 (field, width) pairs and reaching the same entry points. So
the façade's two jobs should have cost little: nearly every engine instantiation they need was
one the package had. The release wheel grew by 46% all the same.

| `maturin build --release` | Before the ring objects | With them | Façade inline |
|---|---|---|---|
| commit | `e5a874fa` | `841675f9` | `f62f3400` |
| wheel | 29.9 MB | 43.8 MB | 30.5 MB |
| library in the wheel | 112.1 MB | 160.7 MB | 114.5 MB |
| build wall | 451 s | 615 s | 434 s |
| peak resident memory of one rustc | 9.6 GiB | 15.3 GiB | 10.0 GiB |

`841675f9` is the head of #2418, whose tree `fec46958` is on `main`. #2418 and this issue's text
quote the first two peaks as 10.3 and 16.4 GiB; those are the same byte counts divided by 10^9.

## Where it went

A job is a generic function over the field and the width, and `with_ring` names it at every pair
it serves. It is compiled in the crate that names it. The façade's methods were ordinary
functions: not generic, not inline, and public. Such a function is compiled into the crate that
defines it, so with the feature on the **library** compiled `ElementJob` and `IdealJob` at every
pair, and with them F4, saturation, the radical and the solver over each.

`rustc -Zdump-mono-stats` on an unoptimized build of the package shows it, as instantiations of
each of the two crates:

| | Library (as the package builds it) | Extension |
|---|---|---|
| Before the ring objects (`e5a874fa`, feature off) | 901,944 | 583,156 |
| With them (`fec46958`, feature on) | 1,431,551 | 71,424 |
| Façade inline (`f62f3400`, feature on) | 901,997 | 601,791 |

The library figures of the first two rows were read at `2f0f51a8`, whose `src/` is `e5a874fa`'s.

- **In the middle row the library holds 529,607 instantiations more**, and the extension 511,732
  fewer than before. An unoptimized build shares generic instantiations across crates, so the
  extension took the library's copies of the engines in place of its own: the total moved from
  one crate to the other and grew by 17,875.
- **An optimized build does not share them** (`-Zshare-generics` defaults to off from
  `opt-level = 2`). There the extension compiled its 583,156 again beside the library's 529,607,
  and the wheel carried the engines twice. That is the 48.6 MB of library and the 164 s.
- The library's rustc peaked at 17.8 GiB on the middle row, unoptimized, against 10.1 GiB on the
  other two.

## The change

An inline function is compiled where it is called. With `#[inline]` on every inherent method of
the three types, the private ones on the way to `with_ring` included, the library holds none of
the façade's jobs again (901,997, 53 more than with the feature off), and the extension
compiles them beside its own, where each engine instantiation is one both use. The whole of the
ring objects then costs the extension 18,635 instantiations, 3.2%. One method left out is
compiled into the library and takes its job with it.

**In every build, that moved the cost onto the tests.** A crate that calls the façade and has no
jobs of its own compiles the façade's jobs itself, and under edition 2021 every doctest is such
a crate. One doctest that takes an ideal then cost 100 s and 8.7 GiB of rustc, where it had
linked to the library's copy in seconds. The `Runtime ring` CI job runs those doctests four at
a time on a 16 GB runner: it passed once in 15 minutes and on the next run the runner stopped
answering during the doctests (run 51894270246).

**So the attribute is `#[cfg_attr(not(debug_assertions), inline)]`.** The two kinds of build want
opposite things, and for the same reason:

| Build | Shares instantiations across crates | The façade's jobs are compiled |
|---|---|---|
| Unoptimized | yes | once, in the library; tests and doctests link to that copy |
| Optimized | no | in the calling crate, beside its own jobs |

`debug_assertions` stands for "unoptimized" here: no profile in the repository sets one without
the other. At `f27e406c` the 140 doctests of the `Runtime ring` job take 61 s on the laptop
again. The price is the one `main` already paid: the unoptimized library with the feature on
peaks at 17.8 GiB, so the swap step of the `Runtime ring` and `Python bindings` jobs stays, and
the unoptimized rows of the table above are those of `fec46958` again.

Nothing about what a method does changes. `tests/runtime_ring.rs` reads the two source files and
fails for an inherent method without the attribute, since no test of behaviour would notice one.

## The nightly wheel job

The `Python wheels` workflow, dispatched on each branch without publishing:

| | `linux-x86_64` job | `macos-arm64` build step |
|---|---|---|
| `main` before the ring objects (scheduled runs, 23 to 25 December) | 13 to 20 min | 21 to 31 min for the whole job |
| With the ring objects (run 51873383786) | 28 min | 73 min 43 s |
| Façade inline (run 51887592151, at `be7f3da5`) | 18 min | 33 min 36 s, 35 min for the whole job |

Both jobs passed all 102 of the package's tests on the built wheel. That run had the attribute
in every build; the wheel is a release build, which the later condition does not change. The macOS job is back inside
its range before the ring objects.

## Not done

- **The package's string functions and the façade are still two sets of jobs.** With one crate
  compiling both they share their engines, which was the duplication that cost; routing the
  string functions through the façade would remove a few thousand instantiations more and is not
  worth the change for that.
- **The library's own 901,944 instantiations**, the solver adapter's built-in (prime, width)
  pairs, are #2167's subject and untouched here.
