## Library builds (wall seconds, median [min, max])

| profile | lto | cgu | incr | cold `--lib` | `zeebra` unit: front end + codegen | edit `src/fields` | edit `src/grobner/f4` | edit hot multiply | peak RSS GiB | load1 |
|---|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| P0 | fat | 1 | no | 668 [646, 693] n=4 | 29 + 654 | 694 [671, 733] n=3 | 693 [641, 789] n=3 | — | 7.3 | 9–35 |
| P4 | thin | 1 | no | 700 [681, 746] n=3 | 27 + 671 | 693 [656, 777] n=3 | 684 [677, 693] n=3 | — | 7.3 | 10–42 |
| P1 | thin | 16 | no | 76 [72, 77] n=3 | 29 + 44 | 74 [70, 79] n=3 | 70 [70, 74] n=3 | — | 6.2 | 10–29 |
| P2 | false | 16 | no | 122 [116, 124] n=3 | 31 + 89 | 113 [112, 120] n=3 | 118 [115, 120] n=3 | — | 6.2 | 12–24 |
| P3a | false | 64 | no | 119 [119, 119] n=1 | 27 + 89 | 115 [115, 115] n=1 | 117 [117, 117] n=1 | — | 6.7 | 10–18 |
| P3b | false | 256 | no | 120 [117, 123] n=3 | 26 + 90 | 119 [116, 120] n=3 | 122 [119, 122] n=3 | — | 7.0 | 17–41 |
| P5 | off | 16 | no | 90 [89, 91] n=3 | 25 + 62 | 90 [89, 91] n=3 | 90 [87, 90] n=3 | — | 6.4 | 10–12 |
| P0 | fat | 1 | yes | 866 [866, 866] n=1 | 44 + 818 | 9 [9, 9] n=1 | — | 861 [861, 861] n=1 | 9.0 | 10–35 |
| P1 | thin | 16 | yes | 81 [78, 85] n=3 | 35 + 44 | 8 [8, 9] n=3 | — | 25 [23, 26] n=3 | 6.9 | 12–22 |
| P2 | false | 16 | yes | 137 [130, 137] n=3 | 39 + 92 | 8 [8, 9] n=3 | — | 70 [69, 71] n=3 | 7.2 | 12–22 |

## Many-target builds (wall seconds, median [min, max]; library already built)

| profile | lto | cgu | incr | `--examples` | CPU-hours | slowest example unit | all but the slowest done | edit, then the first `--example` | `cargo bench --no-run` | peak RSS GiB | `-j` | load1 |
|---|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| P0 | fat | 1 | no | 5154 [5154, 5154] n=1 | 5.3 | m34_matrix 4108 | 2192 | 760 [730, 761] n=3 | 366 [366, 366] n=1 | 22.5 | 16 | 11–47 |
| P4 | thin | 1 | no | — | — | — | — | 771 [746, 794] n=3 | — | 7.3 | — | 17–44 |
| P1 | thin | 16 | no | 671 [639, 713] n=3 | 5.6 | m34_matrix 544 | 482 | 83 [82, 86] n=3 | 45 [45, 51] n=3 | 19.4 | 48 | 12–31 |
| P2 | false | 16 | no | 556 [541, 557] n=3 | 3.4 | m34_matrix 414 | 341 | 125 [125, 125] n=2 | 37 [37, 37] n=2 | 17.6 | 48 | 13–35 |
| P3a | false | 64 | no | 544 [544, 544] n=1 | 3.5 | m34_matrix 393 | 316 | 142 [142, 142] n=1 | 39 [39, 39] n=1 | 19.1 | 48 | 12–41 |
| P3b | false | 256 | no | 567 [559, 600] n=3 | 3.6 | m34_matrix 400 | 330 | 126 [121, 128] n=3 | 37 [37, 38] n=3 | 19.0 | 48 | 12–22 |
| P5 | off | 16 | no | 389 [389, 389] n=1 | 2.3 | m34_matrix 296 | 237 | 97 [96, 97] n=3 | 30 [30, 30] n=1 | 17.7 | 48 | 10–11 |

## Warm research loop (wall seconds): edit the hot multiply, rebuild one example

The examples' library unit is already built, so this is the edit loop as it repeats.

| profile | lto | cgu | incr | first example build after `--lib` | hot edit, then `--example f4_profile` | peak RSS GiB | load1 |
|---|---|---:|---|---:|---:|---:|---:|
| P1 | thin | 16 | no | 81 [81, 81] n=1 | 78 [76, 80] n=3 | 6.2 | 5–12 |
| P2 | false | 16 | no | 124 [124, 124] n=1 | 119 [119, 121] n=3 | 6.2 | 10–12 |
| P5 | off | 16 | no | 100 [100, 100] n=1 | 97 [91, 103] n=3 | 6.4 | 11–25 |
| P1 | thin | 16 | yes | 88 [88, 88] n=1 | 28 [28, 28] n=3 | 4.6 | 7–11 |
| P2 | false | 16 | yes | 140 [140, 140] n=1 | 73 [73, 73] n=3 | 7.1 | 9–20 |
| P5 | off | 16 | yes | 105 [105, 105] n=1 | 31 [31, 32] n=3 | 2.5 | 6–10 |

156 records, 0 failed; cpuset width 96; taken 2026-11-29T13:07:31-05:00 to 2026-11-29T17:38:01-05:00.
