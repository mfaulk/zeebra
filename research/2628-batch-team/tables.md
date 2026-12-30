| Group | Row | Workers | Pairs | Z0 median (s) | cand median (s) | cand ÷ Z0, median pair | range | peak ratio, median pair | max | digests |
|---|---|--:|--:|--:|--:|--:|---|--:|--:|---|
| b8 | `babybear/bilinear-8x8-s1` | 32 | 2 | 487.370 | 459.901 | 0.944 | 0.933–0.955 | 1.056 | 1.059 | one `b7363eeebc66` |
| h | `babybear/bilinear-4x12-s8014` | 8 | 5 | 16.371 | 15.257 | 0.929 | 0.928–0.936 | 0.829 | 0.841 | one `cb899664f389` |
| h | `babybear/bilinear-4x12-s8014` | 32 | 4 | 10.209 | 8.982 | 0.880 | 0.874–0.887 | 0.874 | 0.883 | one `cb899664f389` |
| s | `babybear/bilinear-4x12-s1` | 32 | 4 | 10.220 | 8.995 | 0.879 | 0.874–0.886 | 0.865 | 0.880 | one `4067d57a284e` |
| st | `babybear/bilinear-4x12-s8014` | 32 | 3 | 10.396 | 9.204 | 0.884 | 0.877–0.890 | 0.865 | 0.867 | one `cb899664f389` |

| Row | Workers | Clock | Z0 median (s) | cand median (s) | saved (s) |
|---|--:|---|--:|--:|--:|
| `babybear/bilinear-4x12-s8014` | 32 | `selection_ns` | 0.904 | 0.292 | 0.613 |
| `babybear/bilinear-4x12-s8014` | 32 | `criteria_ns` | 0.951 | 0.861 | 0.090 |
| `babybear/bilinear-4x12-s8014` | 32 | `elimination_setup_ns` | 0.743 | 0.215 | 0.529 |
| `babybear/bilinear-4x12-s8014` | 32 | `elimination_settle_ns` | 0.402 | 0.385 | 0.017 |

44 attempts, 5 flagged
- `488178f9bb8c:5:0` st-cand babybear/bilinear-4x12-s8014 w=32: sibling cpu 96 busy 8.4%; sibling cpu 96 busy 8.4%
- `488178f9bb8c:18:0` st-z0 babybear/bilinear-4x12-s8014 w=32: sibling cpu 97 busy 17.3%; sibling cpu 97 busy 17.3%
- `488178f9bb8c:20:0` h-z0 babybear/bilinear-4x12-s8014 w=32: sibling cpu 96 busy 11.1%; sibling cpu 97 busy 5.5%; sibling cpu 96 busy 11.1%; sibling cpu 97 busy 5.5%
- `488178f9bb8c:22:0` s-z0 babybear/bilinear-4x12-s1 w=32: sibling cpu 96 busy 16.1%; sibling cpu 96 busy 16.1%
- `488178f9bb8c:23:0` s-cand babybear/bilinear-4x12-s1 w=32: sibling cpu 96 busy 21.8%; sibling cpu 96 busy 21.8%
