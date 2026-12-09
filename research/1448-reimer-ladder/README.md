# Reimer-7 and Reimer-8 laptop controls

All eight public gamba fixtures for Reimer-6 through Reimer-9 matched the
generated inputs at GF(32003) and Mersenne31 after normalization. The source
revision and fixture identities are recorded in `laptop.json.gz`. The campaign
manifest already freezes the primary Reimer rows.

The development read used eight workers on macOS arm64, with the release build
at `3dde5bab` plus the quotient-cap instrumentation. Each Zeebra attempt had a
90-second cooperative wall cap and the stock live-byte budget.

| Rung at GF(32003) | Conventional F4 | Dispatcher | Forced signature F4 | Basis size | Quotient dimension |
|---|---|---|---|---:|---:|
| Reimer-7 | Complete | Complete, DegreeSpread | Complete | 227 | 2,880 |
| Reimer-8 | Complete | Complete, DegreeSpread | Live-byte stop | 612 | 14,400 |

The forced Reimer-8 stop requested 5,577,112,664 live bytes against the
3,000,000,000-byte budget. Each completed arm's reduced basis digest agreed
with exact msolve 0.11.0 (`-g 2 -l 2`). Zeebra enumerated the standard
monomials, using the Bézout bound as an enumeration cap. The observed dimensions
are smaller than the respective 40,320 and 362,880 bounds.

The input exponents are at most ten and the laptop runs reached completion or a
typed resource stop. The monomial type uses `u32` exponents and a `u64` total
degree. Reimer-9 and Reimer-10 still need their own runtime capacity and
resource checks on the bench host.

Build with `cargo build --release --features research-sigf4 --example
m33_qualify` and run `bash research/1448-reimer-ladder/laptop.sh
target/release/examples/m33_qualify /path/to/gamba /path/to/new-output`.
The script also uses `msolve` on the path. Raw elapsed times in the records are
unpinned development observations.
