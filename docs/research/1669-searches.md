# Reducer searches in the round-table replay (#1669)

**Verdict:** reference. All 1,163,966 symbolic searches reproduce the engine's choice on one and eight workers. Scaling remains unmeasured.

**Measured at:** `cba048d423fb322a234dbb75ef39e47148c18353`, the last
revision before #1884 retired the screen, with the private overlay
described in [the reproduction instructions](../../research/1669-searches/README.md).
Panel scripts at `b6282952e4a4e9d65ebdfcbbd064ddf7733f8cff`, 2026-12-13,
Apple M4 Pro, macOS arm64, rustc 1.95.0, release without LTO.

The [original screen](1653-round-table.md) counted a search at the first
sighting of each column. The new version replays the decision too. Each
of the five new traces embeds the original lookup stream, checked byte
for byte by SHA-256 against the [old hashes](../../research/1653-table-rounds/traces.sha256).
The [new hashes](../../research/1669-searches/traces.sha256) cover the
extended files. The old timing records still describe the original work.

## What the readers do

A batch starts with a snapshot of the basis in insertion order. From
the leads and recorded ratio ranks, the loader rebuilds the same lead
index before replay. Each search supplies a column id, the previous
cache state, the path the engine took and its answer. The previous
state makes queries within a round independent.

Inside the rows clock, before the round's row pieces, the same team
takes chunks of queries. A cache hit returns the prior reducer. A scan
tests masks and divisibility on the appended part of the basis, comparing
shifted signatures and preferring the newest on a tie. An indexed query
runs the original trie search. The recorded answer is used only for
comparison. Final interreduction remains outside the symbolic screen.

## Counts

| M31 input | Cache hits | Scans | Trie searches | All searches |
|---|---:|---:|---:|---:|
| Eco-13 | 50,528 | 85,148 | 73,993 | 209,669 |
| Katsura-13 | 14 | 52,084 | 92,510 | 144,608 |
| Chandrasekhar-H 13 | 105 | 94,757 | 143,700 | 238,562 |
| Dense MQ-12 | 91 | 27,117 | 29,681 | 56,889 |
| Noon-9 | 82 | 225,138 | 289,018 | 514,238 |

Eco accounts for 50,528 of 50,820 cache hits. On the other four rows
almost every first sighting needs a scan or a trie walk. The 484,244
scans and 628,902 trie walks explain why first sightings alone cannot
stand in for search cost.

The shipped serial arm and the rounds arms at one and eight workers
matched each choice, including absence of a reducer, and the
[digests of columns, rows and table](../../research/1669-searches/counts.md).
The experiment fixes the dispatch path and cache state per query. It
does not time rebuilding the index, updating a shared cache, changing
the search policy or running an end-to-end parallel solver.
