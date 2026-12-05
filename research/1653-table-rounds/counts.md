# #1653: `table_screen --counts-only` at `af100566`

No timing. Every count is deterministic except `merged` and `merge probes` at 8 workers, which depend on the schedule. Default pieces (`--min-terms 16384 --split 4`), workers 1 and 8.

```text

eco-13: 13 variables, 27 batches, at most 8 rounds, 164348 rows, 60655021 lookups
  inserts 27899 (0.046%), first sightings 209669 (0.346%), repeats of a round's own columns 10050732 (16.57%), searches 209669
     shipped: reader pieces 0 of 160 rounds, probes 67676651, deferred 0 (0.00%), merged 0, merge probes 0
    rounds@1: reader pieces 321 of 160 rounds, probes 67710025, deferred 2188531 (3.61%), merged 195193, merge probes 252812
    rounds@8: reader pieces 321 of 160 rounds, probes 67710025, deferred 2188531 (3.61%), merged 508742, merge probes 636528

katsura-13: 13 variables, 15 batches, at most 7 rounds, 108046 rows, 109164655 lookups
  inserts 30890 (0.028%), first sightings 144608 (0.132%), repeats of a round's own columns 10662742 (9.77%), searches 144608
     shipped: reader pieces 0 of 76 rounds, probes 128698865, deferred 0 (0.00%), merged 0, merge probes 0
    rounds@1: reader pieces 172 of 76 rounds, probes 128917268, deferred 1154202 (1.06%), merged 136295, merge probes 181078
    rounds@8: reader pieces 172 of 76 rounds, probes 128917268, deferred 1154202 (1.06%), merged 292751, merge probes 382151

gen-chandrasekhar-h-13: 13 variables, 14 batches, at most 6 rounds, 163300 rows, 153352030 lookups
  inserts 45593 (0.030%), first sightings 238562 (0.156%), repeats of a round's own columns 30104811 (19.63%), searches 238562
     shipped: reader pieces 0 of 54 rounds, probes 168434050, deferred 0 (0.00%), merged 0, merge probes 0
    rounds@1: reader pieces 147 of 54 rounds, probes 168455651, deferred 4763137 (3.11%), merged 227874, merge probes 290893
    rounds@8: reader pieces 147 of 54 rounds, probes 168455651, deferred 4763137 (3.11%), merged 735769, merge probes 932888

mq-full-12-s0: 12 variables, 12 batches, at most 3 rounds, 22702 rows, 64204629 lookups
  inserts 12845 (0.020%), first sightings 56889 (0.089%), repeats of a round's own columns 21915953 (34.13%), searches 56889
     shipped: reader pieces 0 of 35 rounds, probes 75326916, deferred 0 (0.00%), merged 0, merge probes 0
    rounds@1: reader pieces 102 of 35 rounds, probes 75637425, deferred 6642122 (10.35%), merged 56344, merge probes 70399
    rounds@8: reader pieces 102 of 35 rounds, probes 75637425, deferred 6642122 (10.35%), merged 105256, merge probes 129266

noon-9: 9 variables, 17 batches, at most 19 rounds, 371139 rows, 11921953 lookups
  inserts 161785 (1.357%), first sightings 514238 (4.313%), repeats of a round's own columns 2532901 (21.25%), searches 514238
     shipped: reader pieces 0 of 168 rounds, probes 13296785, deferred 0 (0.00%), merged 0, merge probes 0
    rounds@1: reader pieces 168 of 168 rounds, probes 13310113, deferred 2280059 (19.12%), merged 483243, merge probes 645517
    rounds@8: reader pieces 168 of 168 rounds, probes 13310113, deferred 2280059 (19.12%), merged 663037, merge probes 867630
```

A round read whole (`--split 0 --workers 1`):

```text

eco-13: 13 variables, 27 batches, at most 8 rounds, 164348 rows, 60655021 lookups
  inserts 27899 (0.046%), first sightings 209669 (0.346%), repeats of a round's own columns 10050732 (16.57%), searches 209669
     shipped: reader pieces 0 of 160 rounds, probes 67676651, deferred 0 (0.00%), merged 0, merge probes 0
    rounds@1: reader pieces 103 of 160 rounds, probes 67861840, deferred 10226375 (16.86%), merged 195193, merge probes 252812

katsura-13: 13 variables, 15 batches, at most 7 rounds, 108046 rows, 109164655 lookups
  inserts 30890 (0.028%), first sightings 144608 (0.132%), repeats of a round's own columns 10662742 (9.77%), searches 144608
     shipped: reader pieces 0 of 76 rounds, probes 128698865, deferred 0 (0.00%), merged 0, merge probes 0
    rounds@1: reader pieces 48 of 76 rounds, probes 128937156, deferred 10762736 (9.86%), merged 136295, merge probes 181078

gen-chandrasekhar-h-13: 13 variables, 14 batches, at most 6 rounds, 163300 rows, 153352030 lookups
  inserts 45593 (0.030%), first sightings 238562 (0.156%), repeats of a round's own columns 30104811 (19.63%), searches 238562
     shipped: reader pieces 0 of 54 rounds, probes 168434050, deferred 0 (0.00%), merged 0, merge probes 0
    rounds@1: reader pieces 36 of 54 rounds, probes 168966085, deferred 30320560 (19.77%), merged 227874, merge probes 290893

mq-full-12-s0: 12 variables, 12 batches, at most 3 rounds, 22702 rows, 64204629 lookups
  inserts 12845 (0.020%), first sightings 56889 (0.089%), repeats of a round's own columns 21915953 (34.13%), searches 56889
     shipped: reader pieces 0 of 35 rounds, probes 75326916, deferred 0 (0.00%), merged 0, merge probes 0
    rounds@1: reader pieces 28 of 35 rounds, probes 75686985, deferred 21964527 (34.21%), merged 56344, merge probes 70399

noon-9: 9 variables, 17 batches, at most 19 rounds, 371139 rows, 11921953 lookups
  inserts 161785 (1.357%), first sightings 514238 (4.313%), repeats of a round's own columns 2532901 (21.25%), searches 514238
     shipped: reader pieces 0 of 168 rounds, probes 13296785, deferred 0 (0.00%), merged 0, merge probes 0
    rounds@1: reader pieces 71 of 168 rounds, probes 13329218, deferred 2992777 (25.10%), merged 483243, merge probes 645517
```
