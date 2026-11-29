## Regime rows

| Row | Regime | n zf1/grobx | ZF s | grobx s | R | 95% | ZF/Z0 | ZF16/grobx | ZF/exact grobx | RSS ZF/grobx MiB | digests | route |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `gen-chandrasekhar-h-11@wide64` | R1 | 9/9 | 1.073 | 0.979 | 1.095 | 1.091–1.104 | — | 0.736 (0.731–0.746) | 0.009 (0.009–0.009) | 266 / 67 | agree | Signature |
| `gen-chandrasekhar-h-12@wide64` | R1 | 9/9 | 5.126 | 4.903 | 1.045 | 1.043–1.054 | — | 0.562 (0.560–0.565) | — | 914 / 219 | agree | Signature |
| `gen-chandrasekhar-h-13@wide64` | R1 | 9/9 | 26.119 | 25.961 | 1.006 | 1.004–1.008 | — | — | — | 3415 / 773 | agree | Signature |
| `gen-chandrasekhar-h-14@p64` | R1 | 0/3 | — | — | incomplete | | | | | | | |
| `katsura-12@wide64` | R2 | 9/9 | 3.594 | 3.599 | 0.999 | 0.995–1.002 | — | 0.319 (0.317–0.320) | — | 444 / 114 | agree | Signature |
| `eco-12@wide64` | R2 | 9/9 | 1.731 | 1.547 | 1.119 | 1.109–1.124 | — | 0.875 (0.868–0.877) | 0.006 (0.006–0.006) | 166 / 66 | agree | Signature |
| `eco-13@wide64` | R2 | 9/9 | 11.744 | 8.468 | 1.387 | 1.378–1.393 | — | 0.936 (0.930–0.941) | — | 676 / 114 | agree | Signature |
| `katsura-13@w59` | R2 | 9/9 | 26.487 | 26.500 | 0.999 | 0.998–1.002 | 1.002 (1.000–1.003) | 0.215 (0.214–0.216) | — | 1850 / 438 | agree | Signature |
| `eco-14@w59` | R2 | 0/3 | — | — | incomplete | | | | | | | |

## Regime scores (plan §3, §9.10)

| Regime | Score | Geometric mean | 95% | Largest row median | Gate | Verdict |
|---|---|---:|---|---:|---|---|
| R1 | R = ZF ÷ grobx | (1.048) | (1.047–1.053) | (1.095) | competitive | incomplete (3/4 rows); figures in brackets are the completed rows only, not a gate |
| R1 | ZF ÷ Z0 | — | — | — | core | incomplete (0/4 rows) |
| R1 | ZF16 ÷ grobx | (0.643) | (0.641–0.647) | (0.736) | latency | incomplete (2/4 rows); figures in brackets are the completed rows only, not a gate |
| R2 | R = ZF ÷ grobx | (1.116) | (1.113–1.118) | (1.387) | competitive | incomplete (4/5 rows); figures in brackets are the completed rows only, not a gate |
| R2 | ZF ÷ Z0 | (1.002) | (1.000–1.003) | (1.002) | core | incomplete (1/5 rows); figures in brackets are the completed rows only, not a gate |
| R2 | ZF16 ÷ grobx | (0.486) | (0.485–0.488) | (0.936) | latency | incomplete (4/5 rows); figures in brackets are the completed rows only, not a gate |

## Core improvement per family (ZF ÷ Z0; §3 row 2 needs two families ≥ 1.15×, upper < 1)

- katsura: ZF/Z0 = 1.002 (1.000–1.003), gain 0.998×, does not qualify

## Untouched M34 cohort (diagnostic; ZF ÷ grobx at one worker)

Attempt outcomes: {'grobx': {'complete': 401, 'stopped': 3, 'contaminated': 4}, 'zf1': {'complete': 395, 'stopped': 8, 'contaminated': 5}}

| Row | Family | n | ZF s | grobx s | R | 95% | RSS ZF/grobx MiB | digests |
|---|---|---:|---:|---:|---:|---|---|---|
| `sd-bjoerk-8@p31` | sd/classical/bjoerk_8 | 5/5 | 0.015 | 0.004 | 3.446 | 3.441–3.479 | 24 / 24 | agree |
| `sd-bjoerk-8@p64` | sd/classical/bjoerk_8 | 5/5 | 0.017 | 0.008 | 2.259 | 2.256–2.268 | 24 / 24 | agree |
| `sd-caprasse@p31` | sd/classical/caprasse | 5/5 | 0.001 | 0.001 | 0.621 | 0.614–0.638 | 24 / 24 | agree |
| `sd-caprasse@p64` | sd/classical/caprasse | 5/5 | 0.001 | 0.001 | 0.680 | 0.657–0.687 | 24 / 24 | agree |
| `sd-czapor-86a@p31` | sd/classical/czapor-86a | 5/5 | 0.000 | 0.000 | 0.480 | 0.456–0.490 | 24 / 24 | agree |
| `sd-czapor-86a@p64` | sd/classical/czapor-86a | 5/5 | 0.000 | 0.000 | 0.624 | 0.593–0.648 | 24 / 24 | agree |
| `sd-fee-1@p31` | sd/classical/fee_1 | 5/5 | 0.001 | 0.001 | 0.698 | 0.689–0.707 | 24 / 24 | agree |
| `sd-fee-1@p64` | sd/classical/fee_1 | 5/5 | 0.001 | 0.001 | 0.690 | 0.685–0.704 | 24 / 24 | agree |
| `sd-fee-2@p31` | sd/classical/fee_1 | — | — | — | — | — | — | {'grobx': 'complete', 'zf1': 'stopped'} |
| `sd-fee-2@p64` | sd/classical/fee_1 | — | — | — | — | — | — | {'grobx': 'complete', 'zf1': 'stopped'} |
| `sd-rose@p31` | sd/classical/rose | 5/5 | 0.001 | 0.001 | 0.892 | 0.882–0.960 | 24 / 24 | agree |
| `sd-rose@p64` | sd/classical/rose | 5/5 | 0.001 | 0.001 | 0.900 | 0.887–0.920 | 24 / 24 | agree |
| `sd-singular-schwarz-11@p31` | sd/schwarz | 4/5 | 0.050 | 0.032 | 1.543 | 1.534–1.553 | 24 / 24 | agree |
| `sd-singular-schwarz-11@p64` | sd/schwarz | 5/1 | 0.051 | 0.042 | 1.238 | 1.235–1.243 | 24 / 24 | agree |
| `sd-verschelde-chemkin@p31` | sd/chemkin | 5/5 | 0.003 | 0.002 | 1.422 | 1.417–1.448 | 25 / 25 | agree |
| `sd-verschelde-chemkin@p64` | sd/chemkin | 5/5 | 0.003 | 0.003 | 1.088 | 1.080–1.095 | 25 / 25 | agree |
| `sd-verschelde-virasoro@p31` | sd/virasoro | 5/5 | 0.012 | 0.005 | 2.496 | 2.477–2.507 | 25 / 25 | agree |
| `sd-verschelde-virasoro@p64` | sd/virasoro | 5/5 | 0.014 | 0.011 | 1.210 | 1.206–1.217 | 25 / 25 | agree |
| `zb-blk-2x4-c0-s1@p31` | zb/coupled-blocks | 5/5 | 0.000 | 0.000 | 0.595 | 0.577–0.616 | 25 / 25 | agree |
| `zb-blk-2x4-c0-s1@p64` | zb/coupled-blocks | 5/5 | 0.000 | 0.000 | 0.723 | 0.710–0.756 | 25 / 25 | agree |
| `zb-blk-2x4-c1-s1@p31` | zb/coupled-blocks | 5/5 | 0.001 | 0.001 | 0.764 | 0.753–0.783 | 25 / 25 | agree |
| `zb-blk-2x4-c1-s1@p64` | zb/coupled-blocks | 5/5 | 0.001 | 0.001 | 0.777 | 0.764–0.807 | 25 / 25 | agree |
| `zb-blk-2x4-c2-s1@p31` | zb/coupled-blocks | 5/5 | 0.012 | 0.005 | 2.493 | 2.477–2.504 | 25 / 25 | agree |
| `zb-blk-2x4-c2-s1@p64` | zb/coupled-blocks | 5/5 | 0.013 | 0.012 | 1.025 | 1.019–1.029 | 25 / 25 | agree |
| `zb-blk-2x6-c0-s1@p31` | zb/coupled-blocks | 5/5 | 0.002 | 0.002 | 1.592 | 1.570–1.603 | 25 / 25 | agree |
| `zb-blk-2x6-c0-s1@p64` | zb/coupled-blocks | 5/5 | 0.003 | 0.002 | 1.256 | 1.250–1.272 | 25 / 25 | agree |
| `zb-blk-2x6-c2-s1@p31` | zb/coupled-blocks | 5/5 | 13.700 | 2.967 | 4.617 | 4.603–4.639 | 1046 / 215 | agree |
| `zb-blk-2x6-c2-s1@p64` | zb/coupled-blocks | 5/5 | 15.579 | 16.124 | 0.966 | 0.959–0.971 | 1112 / 263 | agree |
| `zb-blk-3x3-c0-s1@p31` | zb/coupled-blocks | 5/5 | 0.000 | 0.000 | 0.475 | 0.461–0.531 | 67 / 67 | agree |
| `zb-blk-3x3-c0-s1@p64` | zb/coupled-blocks | 5/5 | 0.000 | 0.000 | 0.600 | 0.583–0.625 | 67 / 67 | agree |
| `zb-blk-3x3-c3-s1@p31` | zb/coupled-blocks | 3/5 | 0.023 | 0.008 | 2.788 | 2.780–2.794 | 67 / 67 | agree |
| `zb-blk-3x3-c3-s1@p64` | zb/coupled-blocks | 3/5 | 0.025 | 0.017 | 1.416 | 1.412–1.426 | 67 / 67 | agree |
| `zb-blk-3x4-c3-s1@p31` | zb/coupled-blocks | 5/5 | 5.905 | 2.084 | 2.833 | 2.824–2.913 | 578 / 127 | agree |
| `zb-blk-3x4-c3-s1@p64` | zb/coupled-blocks | 5/5 | 6.495 | 8.088 | 0.803 | 0.800–0.806 | 615 / 157 | agree |
| `zb-nr-10-e1-collide-s1@p31` | zb/nonradical-triangular | 5/5 | 0.345 | 0.064 | 5.412 | 5.381–5.469 | 50 / 23 | agree |
| `zb-nr-10-e1-collide-s1@p64` | zb/nonradical-triangular | 5/5 | 0.402 | 0.341 | 1.180 | 1.172–1.211 | 62 / 31 | agree |
| `zb-nr-12-e1-collide-s1@p31` | zb/nonradical-triangular | 5/5 | 12.564 | 1.604 | 7.834 | 7.691–7.880 | 750 / 140 | agree |
| `zb-nr-12-e1-collide-s1@p64` | zb/nonradical-triangular | 5/5 | 14.642 | 12.715 | 1.152 | 1.149–1.158 | 797 / 216 | agree |
| `zb-nr-5-e2-collide-s1@p31` | zb/nonradical-triangular | 5/5 | 0.012 | 0.002 | 5.782 | 5.734–5.817 | 64 / 63 | agree |
| `zb-nr-5-e2-collide-s1@p64` | zb/nonradical-triangular | 5/5 | 0.014 | 0.004 | 3.151 | 3.138–3.161 | 63 / 63 | agree |
| `zb-nr-6-e1-collide-s1@p31` | zb/nonradical-triangular | 5/5 | 0.001 | 0.001 | 1.113 | 1.070–1.158 | 63 / 63 | agree |
| `zb-nr-6-e1-collide-s1@p64` | zb/nonradical-triangular | 5/5 | 0.001 | 0.001 | 1.034 | 1.027–1.041 | 63 / 63 | agree |
| `zb-nr-6-e1-distinct-s1@p31` | zb/nonradical-triangular | 5/5 | 0.001 | 0.001 | 1.250 | 1.234–1.267 | 63 / 63 | agree |
| `zb-nr-6-e1-distinct-s1@p64` | zb/nonradical-triangular | 5/5 | 0.001 | 0.001 | 1.077 | 1.074–1.088 | 63 / 63 | agree |
| `zb-nr-8-e1-collide-s1@p31` | zb/nonradical-triangular | 5/5 | 0.013 | 0.004 | 3.217 | 3.208–3.240 | 63 / 63 | agree |
| `zb-nr-8-e1-collide-s1@p64` | zb/nonradical-triangular | 5/5 | 0.015 | 0.012 | 1.307 | 1.303–1.315 | 63 / 63 | agree |
| `zb-nr-8-e1-distinct-s1@p31` | zb/nonradical-triangular | 5/5 | 0.019 | 0.005 | 3.808 | 3.794–3.836 | 63 / 63 | agree |
| `zb-nr-8-e1-distinct-s1@p64` | zb/nonradical-triangular | 5/5 | 0.023 | 0.015 | 1.493 | 1.488–1.499 | 63 / 63 | agree |
| `zb-pd-12-24-d2-s1@p31` | zb/planted-dense | 5/5 | 0.142 | 0.017 | 8.162 | 8.019–8.204 | 63 / 63 | agree |
| `zb-pd-12-24-d2-s1@p64` | zb/planted-dense | 5/5 | 0.168 | 0.070 | 2.391 | 2.370–2.412 | 63 / 63 | agree |
| `zb-pd-14-14-d2-s1@p31` | zb/planted-dense | — | — | — | — | — | — | {'grobx': 'complete', 'zf1': 'stopped'} |
| `zb-pd-14-14-d2-s1@p64` | zb/planted-dense | — | — | — | — | — | — | {'grobx': 'stopped', 'zf1': 'stopped'} |
| `zb-pd-6-6-d3-s1@p31` | zb/planted-dense | 5/5 | 0.097 | 0.022 | 4.294 | 4.245–4.318 | 64 / 64 | agree |
| `zb-pd-6-6-d3-s1@p64` | zb/planted-dense | 5/5 | 0.115 | 0.099 | 1.165 | 1.131–1.183 | 64 / 64 | agree |
| `zb-pd-7-10-mixed-s1@p31` | zb/planted-dense | 5/5 | 0.014 | 0.004 | 3.428 | 3.419–3.453 | 64 / 64 | agree |
| `zb-pd-7-10-mixed-s1@p64` | zb/planted-dense | 5/5 | 0.016 | 0.015 | 1.060 | 1.057–1.061 | 64 / 64 | agree |
| `zb-pd-8-8-d2-s1@p31` | zb/planted-dense | 5/5 | 0.019 | 0.005 | 3.796 | 3.785–3.804 | 64 / 64 | agree |
| `zb-pd-8-8-d2-s1@p64` | zb/planted-dense | 5/5 | 0.023 | 0.015 | 1.495 | 1.489–1.515 | 64 / 64 | agree |
| `zb-ps-10-15-d2-t12-s1@p31` | zb/planted-sparse | 5/5 | 0.064 | 0.011 | 5.638 | 5.616–5.655 | 64 / 64 | agree |
| `zb-ps-10-15-d2-t12-s1@p64` | zb/planted-sparse | 5/5 | 0.073 | 0.038 | 1.916 | 1.911–1.919 | 64 / 64 | agree |
| `zb-ps-10-15-d2-t12-s2@p31` | zb/planted-sparse | 5/5 | 0.057 | 0.008 | 6.839 | 6.791–6.863 | 64 / 64 | agree |
| `zb-ps-10-15-d2-t12-s2@p64` | zb/planted-sparse | 5/5 | 0.066 | 0.031 | 2.134 | 2.121–2.165 | 64 / 64 | agree |
| `zb-ps-14-21-d2-t16-s1@p31` | zb/planted-sparse | 5/5 | 8.520 | 0.564 | 15.098 | 14.836–15.335 | 165 / 64 | agree |
| `zb-ps-14-21-d2-t16-s1@p64` | zb/planted-sparse | 5/5 | 11.074 | 4.155 | 2.665 | 2.639–3.896 | 165 / 64 | agree |
| `zb-ps-16-16-d2-t18-s1@p31` | zb/planted-sparse | — | — | — | — | — | — | {'grobx': 'stopped', 'zf1': 'stopped'} |
| `zb-ps-16-16-d2-t18-s1@p64` | zb/planted-sparse | — | — | — | — | — | — | {'grobx': 'stopped', 'zf1': 'stopped'} |
| `zb-ps-8-8-d3-t10-s1@p31` | zb/planted-sparse | — | — | — | — | — | — | {'grobx': 'complete', 'zf1': 'stopped'} |
| `zb-ps-8-8-d3-t10-s1@p64` | zb/planted-sparse | — | — | — | — | — | — | {'grobx': 'complete', 'zf1': 'stopped'} |
| `zb-toric-rnc-5@p64` | zb/toric | 5/5 | 0.000 | 0.000 | 0.634 | 0.585–0.652 | 64 / 64 | agree |
| `zb-toric-rnc-8-slice-s1@p64` | zb/toric | 5/5 | 0.001 | 0.001 | 1.015 | 1.002–1.050 | 64 / 64 | agree |
| `zb-toric-segre-3x3-slice-s1@p64` | zb/toric | 5/5 | 0.000 | 0.000 | 0.774 | 0.762–0.804 | 64 / 64 | agree |
| `zb-toric-segre-3x3@p64` | zb/toric | 5/5 | 0.000 | 0.000 | 0.623 | 0.603–0.650 | 64 / 64 | agree |
| `zb-toric-segre-3x5-slice-s1@p64` | zb/toric | 5/5 | 0.002 | 0.001 | 1.729 | 1.699–1.737 | 64 / 64 | agree |
| `zb-toric-segre-4x4-slice-s1@p64` | zb/toric | 5/5 | 0.003 | 0.001 | 1.923 | 1.892–1.943 | 64 / 64 | agree |
| `zb-tri-5-d3-s1@p31` | zb/hidden-triangular | 5/5 | 0.023 | 0.003 | 8.659 | 8.588–8.693 | 64 / 64 | agree |
| `zb-tri-5-d3-s1@p64` | zb/hidden-triangular | 5/5 | 0.027 | 0.007 | 3.972 | 3.965–3.992 | 64 / 64 | agree |
| `zb-tri-6-d2-s1@p31` | zb/hidden-triangular | 5/5 | 0.001 | 0.001 | 1.235 | 1.232–1.256 | 64 / 64 | agree |
| `zb-tri-6-d2-s1@p64` | zb/hidden-triangular | 5/5 | 0.001 | 0.001 | 1.083 | 1.068–1.086 | 64 / 64 | agree |
| `zb-tri-8-d2-s1@p31` | zb/hidden-triangular | 5/5 | 0.019 | 0.005 | 3.803 | 3.777–3.843 | 64 / 64 | agree |
| `zb-tri-8-d2-s1@p64` | zb/hidden-triangular | 5/5 | 0.023 | 0.015 | 1.486 | 1.482–1.495 | 64 / 64 | agree |
| `zb-tri-hidden-11-d2-s1@p31` | zb/hidden-triangular | 5/5 | 3.404 | 0.398 | 8.553 | 8.316–8.724 | 353 / 75 | agree |
| `zb-tri-hidden-11-d2-s1@p64` | zb/hidden-triangular | 5/5 | 3.937 | 2.784 | 1.414 | 1.406–1.424 | 376 / 90 | agree |
| `zb-tri-hidden-5-d3-s1@p31` | zb/hidden-triangular | 5/5 | 0.024 | 0.003 | 8.578 | 8.543–8.668 | 63 / 23 | agree |
| `zb-tri-hidden-5-d3-s1@p64` | zb/hidden-triangular | 5/5 | 0.028 | 0.007 | 3.997 | 3.983–4.192 | 24 / 24 | agree |
| `zb-tri-hidden-6-d2-s1@p31` | zb/hidden-triangular | 5/5 | 0.001 | 0.001 | 1.244 | 1.220–1.295 | 24 / 24 | agree |
| `zb-tri-hidden-6-d2-s1@p64` | zb/hidden-triangular | 5/5 | 0.001 | 0.001 | 1.077 | 1.071–1.096 | 24 / 24 | agree |
| `zb-tri-hidden-8-d2-s1@p31` | zb/hidden-triangular | 5/5 | 0.019 | 0.005 | 3.785 | 3.774–3.820 | 24 / 24 | agree |
| `zb-tri-hidden-8-d2-s1@p64` | zb/hidden-triangular | 5/5 | 0.023 | 0.015 | 1.491 | 1.484–1.494 | 24 / 24 | agree |

Family-weighted geometric mean R over 14 families: 1.422
- sd/chemkin: 1.244 over 2 rows
- sd/classical/bjoerk_8: 2.790 over 2 rows
- sd/classical/caprasse: 0.650 over 2 rows
- sd/classical/czapor-86a: 0.548 over 2 rows
- sd/classical/fee_1: 0.694 over 2 rows
- sd/classical/rose: 0.896 over 2 rows
- sd/schwarz: 1.382 over 2 rows
- sd/virasoro: 1.738 over 2 rows
- zb/coupled-blocks: 1.184 over 16 rows
- zb/hidden-triangular: 2.644 over 14 rows
- zb/nonradical-triangular: 2.127 over 14 rows
- zb/planted-dense: 2.588 over 8 rows
- zb/planted-sparse: 4.303 over 6 rows
- zb/toric: 1.005 over 6 rows
Digest disagreements: none; rows without a completed pair: 8
