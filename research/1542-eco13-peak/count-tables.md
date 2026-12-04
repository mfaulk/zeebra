## Heap peak by arm (MiB, exact)

| Row | off | narrow | cut | no lane | no lane, narrow | cut from off | digest equal |
|---|--:|--:|--:|--:|--:|--:|---|
| eco-13@m31 | 153.2 | 153.2 | 0.0% | 125.4 | 111.5 | 27.2% | True |
| katsura-12@m31 | 66.7 | 66.7 | 0.0% | 45.6 | 42.5 | 36.3% | True |
| eco-13@w59 | 125.4 | 111.5 | 11.1% |  |  |  | True |
| katsura-12@w59 | 45.6 | 42.5 | 6.8% |  |  |  | True |

## The batch at the largest counted moment, off (MiB)

| Row | batch | lane | columns | reducer entries | reducer block | of it, column indices | target entries | targets | finals | element entries | elements as field rows | fixed | basis before | counted moment | heap peak | rest |
|---|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| eco-13@m31 | 16 of 27 | True | 20,755 | 8,251,309 | 64.6 | 31.0 | 638,881 | 9.8 | 3.5 | 450,495 | 6.9 | 1.3 | 34.1 | 116.7 | 153.2 | 36.5 |
| katsura-12@m31 | 10 of 12 | True | 10,779 | 5,173,529 | 41.6 | 18.4 | 159,933 | 2.4 | 0.7 | 91,510 | 1.4 | 0.7 | 16.0 | 62.0 | 66.7 | 4.7 |
| eco-13@w59 | 16 of 27 | False | 20,755 | 8,251,309 | 32.3 | 31.5 | 638,881 | 9.8 | 6.9 | 450,495 | 6.9 | 1.3 | 34.1 | 84.4 | 125.4 | 40.9 |
| katsura-12@w59 | 10 of 12 | False | 10,779 | 5,173,529 | 20.1 | 19.7 | 159,933 | 2.4 | 1.4 | 91,510 | 1.4 | 0.7 | 16.0 | 40.6 | 45.6 | 5.0 |

## Against the accept (heap peak, MiB; grobx at return from section 13.4)

| Row | grobx | 1.5 x grobx | off | narrow | narrow / grobx | cut |
|---|--:|--:|--:|--:|--:|--:|
| eco-13@m31 | 60 | 90 | 153.2 | 153.2 | 2.55 | 0.0% |
| katsura-12@m31 | 55 | 82 | 66.7 | 66.7 | 1.21 | 0.0% |
| eco-13@w59 | 80 | 120 | 125.4 | 111.5 | 1.39 | 11.1% |
| katsura-12@w59 | 72 | 108 | 45.6 | 42.5 | 0.59 | 6.8% |
