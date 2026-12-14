# Full-degree point screen (#1980)

[Findings and proof](../../docs/research/full-degree-negative.md).
From `7df2741535353f402c38dc804de210e71faf67e2` with this study directory
added, use a fresh external scratch path. The script leaves that directory
and its results in place.

```sh
bash research/1980-negative/run.sh /tmp/zeebra-1980
```

To reproduce the tables from the retained attempts, run
`python3 -B research/1980-negative/summary.py`. Pass a local JSONL file as
the first argument to check another run. The second table uses the archived
M42 records from [#1779](../1779-s-adoption/README.md).

The preparation script creates a private library and specializes copies of
`try_conversion` and `reconstruct` for fields of known order. The original
functions remain available in the same binary for the reference and fallback.
The screen has no resume API. It takes the partial algebra from the current
complete graded basis, invokes the same scalar projection loop, and inserts
[the gcd check](gate.rs.in) immediately before reconstruction of the shape
relations. [The caller](screen.rs.in) distinguishes a negative, a certified
shape basis with a root stream and an inconclusive projection. Only the
point task uses this result. No lex digest is claimed for a shortcut.

The driver builds each system from the pinned catalog in generator order.
The total clock starts before the graded solve and stops after the point
answer. Input generation, formatting and a redundant substitution check
on both arms are outside it. All times are nanoseconds. The reference uses
the default eager lex search. The screen's gate includes modular powering
and gcd. Positive splitting, lifting and substitution are charged to total.
The panel must take the intended path on every repetition. An inconclusive
screen restarts the complete conversion and search on the same graded
basis. This fallback is tested separately and excluded from the timing panel.

`probe check` runs five systems against the complete route and checks every
monic quadratic over GF(31) against enumeration. Its stdout goes to
`checks.jsonl` in the scratch directory. The collector alternates arm order
over four repetitions of nine rows, one fresh process per arm and repetition.
It rejects a subprocess failure or timeout. The retained digest identifies
the input. Every point is verified against the original system.
