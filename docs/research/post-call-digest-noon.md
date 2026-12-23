# The runner's post-call digest on Noon-10: why streamed took twice the resident time (#2266)

**Verdict:** adopted. `m34_matrix`'s 15–18 s outside the call on Noon-10 was the streamed digest
(#2133's default) ordering deep ties through fixed 256-byte windows. A tied group's window now
scales to the first level's key bytes; time outside the call returns to Z0's (6.7 s BabyBear,
8.0 s w59) with the streamed digest's lower peak kept.
**Measured at:** Zeebra `6c8f520a7c83beae5c0bc860536620617d954138` (the fix, tag
`measured/2266-fix`), against `9b61b171` (Z0), `10a9b4c9`, `51a20e26` and `7c194615`; each
`--release`. Threadripper PRO 5995WX, no reservation, `taskset -c 44`, load average 8–28: dev
figures, not timing records.
**Records:** [`research/2266-noon-digest/`](../../research/2266-noon-digest/README.md).
**Issue:** #2266 (M45); the default it corrects is #2133's
([`post-call-digest-mq16.md`](post-call-digest-mq16.md)).

## 1. Bisect

Every commit before `685955f8` in `9b61b171..59b549c5` has only the resident digest, and that
commit adds `--digest streamed` as an option. `51a20e26` (#2186) makes it the default. Its
parent `10a9b4c9` and it were built and run; the reply's own `digest_ns` carries the whole
difference, and `--digest resident` on the final tree's binary gives Z0's figure back.

Median of three interleaved rounds, `noon-10`, one worker; *outside* is process wall less
`call_ns`:

| Binary | BabyBear outside | `digest_ns` | peak RSS | w59 outside | `digest_ns` | peak RSS |
|---|--:|--:|--:|--:|--:|--:|
| Z0 `9b61b171` | 6.84 s | – | 1,537 MiB | 7.59 s | – | 1,765 MiB |
| `10a9b4c9` (last good) | 6.57 s | 6.41 s | 1,537 MiB | 7.77 s | 7.63 s | 1,765 MiB |
| `51a20e26` (first bad) | 15.17 s | 15.04 s | 1,092 MiB | 19.33 s | 19.20 s | 1,193 MiB |
| final `7c194615` | 15.25 s | 15.12 s | 1,091 MiB | 19.39 s | 19.26 s | 1,193 MiB |
| fix `6c8f520a` | 6.73 s | 6.61 s | 1,091 MiB | 7.99 s | 7.86 s | 1,192 MiB |

`call_ns` is 6.0–6.9 s on every arm, and `basis_sha256` is the same on all five per field.

## 2. Mechanism

The streamed digest orders elements by a window of each one's text and re-renders only the
elements whose windows tie, one window deeper. A render is not a seek: it collects the
element's terms, finds the lead, inverts it and sorts every term by exponent before it writes a
byte. With a fixed 256-byte window, two elements that agree for 30 kB were each rendered, and
their terms sorted, about 120 times.

Noon-10's reduced basis has many such pairs. On BabyBear, at `7249f332` with a counter added,
the ordering made 100,258 renders over 35,576 levels for 10,273 elements, to a tie depth of
31,744 bytes, and took about 12.7 s of the digest; the first level, one render per element,
took 1.4 s. On dense MQ-16, where #2133 measured the default, streamed was the faster digest, so
the cost did not show there.

## 3. Fix

A tied group of `n` among `count` elements compares `window × count ÷ n` bytes at its next
level. One level's keys then never outgrow the first level's, so the scratch bound is unchanged
(`digest_scratch_bytes` is 3.12 MB before and after), and a small group settles in one more
render: 16,646 ordering renders on BabyBear and 17,073 on w59. The reply now carries the count
as `digest_order_renders`.

`examples/support/streamed_digest.rs`'s
`deep_pair_ties_cost_a_bounded_number_of_renders` holds it: 500 pairs agreeing for 30 kB took
118,000 renders before and must take at most three per element, inside the first level's key
budget.

## 4. Not covered

- A basis where most elements share one long prefix keeps a window near 256 bytes and still
  deepens slowly; no corpus row measured here has that shape.
- Only Noon-10 at one worker was run. Noon-9 (1.27–1.33× in the issue) has the same shape and
  was not re-timed, and MQ-16 was not re-run.
- The remaining 6.6–7.9 s is one term sort per element in the first level, one more in the
  final render, and the serial SHA-256.
