## 1. Cells

| Row | Workers | Arm | Kept / run | Call (s), median | min–max | Team clock (s) | Digests |
|---|--:|---|--:|--:|---|--:|---|
| `gf31/mq-dense-20-s20` | 1 | stages | 1 / 1 | 82.252 | 82.252–82.252 | 0.000 | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 8 | stages | 3 / 3 | 12.724 | 12.723–12.732 | 0.426 | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 8 | wall | 3 / 3 | 12.581 | 12.580–12.607 | – | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 16 | stages | 3 / 3 | 7.910 | 7.896–7.938 | 0.263 | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 16 | wall | 3 / 3 | 7.822 | 7.818–7.832 | – | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 32 | stages | 9 / 9 | 5.373 | 5.322–5.486 | 0.212 | ad533735dd05 |
| `gf31/mq-dense-20-s20` | 32 | wall | 9 / 9 | 5.349 | 5.181–5.413 | – | ad533735dd05 |
| `m31/mq-dense-20-s20` | 1 | stages | 1 / 1 | 120.775 | 120.775–120.775 | 0.000 | 0446f6014289 |
| `m31/mq-dense-20-s20` | 8 | stages | 3 / 3 | 20.103 | 20.057–20.125 | 0.424 | 0446f6014289 |
| `m31/mq-dense-20-s20` | 8 | wall | 3 / 3 | 19.959 | 19.902–19.963 | – | 0446f6014289 |
| `m31/mq-dense-20-s20` | 16 | stages | 3 / 3 | 11.722 | 11.697–11.749 | 0.264 | 0446f6014289 |
| `m31/mq-dense-20-s20` | 16 | wall | 3 / 3 | 11.559 | 11.544–11.581 | – | 0446f6014289 |
| `m31/mq-dense-20-s20` | 32 | stages | 9 / 9 | 7.871 | 7.846–8.004 | 0.210 | 0446f6014289 |
| `m31/mq-dense-20-s20` | 32 | wall | 9 / 9 | 7.768 | 7.614–7.988 | – | 0446f6014289 |

## 2. The split

Each stage as seconds, as a share inside the staged attempt, and against the unstaged call.

### 1 worker

| Stage | `gf31/mq-dense-20-s20` | `m31/mq-dense-20-s20` |
|---|---|---|
| `criteria` | 5.296 s, 6.4%, – | 5.249 s, 4.3%, – |
| `pairs` | 0.512 s, 0.6%, – | 0.491 s, 0.4%, – |
| `selection` | 0.274 s, 0.3%, – | 0.267 s, 0.2%, – |
| `extraction` | 0.013 s, 0.0%, – | 0.063 s, 0.1%, – |
| `update` | 0.006 s, 0.0%, – | 0.006 s, 0.0%, – |
| `other` | 0.011 s, 0.0%, – | 0.008 s, 0.0%, – |
| `remainder` | 6.112 s, 7.4%, – | 6.084 s, 5.0%, – |
| `pairs_team` | 0.000 s, 0.0%, – | 0.000 s, 0.0%, – |
| `elimination_setup` | 0.252 s, 0.3%, – | 0.505 s, 0.4%, – |
| `elimination_settle` | 0.298 s, 0.4%, – | 0.328 s, 0.3%, – |
| Symbolic preprocessing | 1.653 s, 2.0% | 1.563 s, 1.3% |
| Elimination | 74.484 s, 90.6% | 113.120 s, 93.7% |
| Staged call, s | 82.252 | 120.775 |
| Unstaged call, s | – | – |

### 8 workers

| Stage | `gf31/mq-dense-20-s20` | `m31/mq-dense-20-s20` |
|---|---|---|
| `criteria` | 0.695 s, 5.5%, 5.5% | 0.693 s, 3.4%, 3.5% |
| `pairs` | 0.235 s, 1.8%, 1.9% | 0.214 s, 1.1%, 1.1% |
| `selection` | 0.279 s, 2.2%, 2.2% | 0.278 s, 1.4%, 1.4% |
| `extraction` | 0.015 s, 0.1%, 0.1% | 0.062 s, 0.3%, 0.3% |
| `update` | 0.004 s, 0.0%, 0.0% | 0.004 s, 0.0%, 0.0% |
| `other` | 0.008 s, 0.1%, 0.1% | 0.006 s, 0.0%, 0.0% |
| `remainder` | 1.232 s, 9.7%, 9.8% | 1.255 s, 6.3%, 6.3% |
| `pairs_team` | 0.426 s, 3.3%, 3.4% | 0.424 s, 2.1%, 2.1% |
| `elimination_setup` | 0.272 s, 2.1%, 2.2% | 0.525 s, 2.6%, 2.6% |
| `elimination_settle` | 0.362 s, 2.8%, 2.9% | 0.392 s, 2.0%, 2.0% |
| Symbolic preprocessing | 0.329 s, 2.6% | 0.304 s, 1.5% |
| Elimination | 11.161 s, 87.7% | 18.511 s, 92.2% |
| Staged call, s | 12.724 | 20.103 |
| Unstaged call, s | 12.581 | 19.959 |

### 16 workers

| Stage | `gf31/mq-dense-20-s20` | `m31/mq-dense-20-s20` |
|---|---|---|
| `criteria` | 0.586 s, 7.4%, 7.5% | 0.585 s, 5.0%, 5.1% |
| `pairs` | 0.227 s, 2.9%, 2.9% | 0.199 s, 1.7%, 1.7% |
| `selection` | 0.283 s, 3.6%, 3.6% | 0.273 s, 2.3%, 2.4% |
| `extraction` | 0.015 s, 0.2%, 0.2% | 0.063 s, 0.5%, 0.5% |
| `update` | 0.004 s, 0.1%, 0.1% | 0.004 s, 0.0%, 0.0% |
| `other` | 0.010 s, 0.1%, 0.1% | 0.007 s, 0.1%, 0.1% |
| `remainder` | 1.125 s, 14.2%, 14.4% | 1.128 s, 9.6%, 9.8% |
| `pairs_team` | 0.263 s, 3.3%, 3.4% | 0.264 s, 2.2%, 2.3% |
| `elimination_setup` | 0.283 s, 3.6%, 3.6% | 0.531 s, 4.5%, 4.6% |
| `elimination_settle` | 0.354 s, 4.5%, 4.5% | 0.406 s, 3.5%, 3.5% |
| Symbolic preprocessing | 0.267 s, 3.4% | 0.241 s, 2.1% |
| Elimination | 6.513 s, 82.3% | 10.330 s, 88.2% |
| Staged call, s | 7.910 | 11.722 |
| Unstaged call, s | 7.822 | 11.559 |

### 32 workers

| Stage | `gf31/mq-dense-20-s20` | `m31/mq-dense-20-s20` |
|---|---|---|
| `criteria` | 0.558 s, 10.4%, 10.4% | 0.555 s, 7.0%, 7.1% |
| `pairs` | 0.220 s, 4.1%, 4.1% | 0.214 s, 2.7%, 2.8% |
| `selection` | 0.277 s, 5.2%, 5.2% | 0.277 s, 3.5%, 3.6% |
| `extraction` | 0.016 s, 0.3%, 0.3% | 0.054 s, 0.7%, 0.7% |
| `update` | 0.004 s, 0.1%, 0.1% | 0.004 s, 0.1%, 0.1% |
| `other` | 0.009 s, 0.2%, 0.2% | 0.013 s, 0.2%, 0.2% |
| `remainder` | 1.093 s, 20.3%, 20.4% | 1.116 s, 14.1%, 14.4% |
| `pairs_team` | 0.212 s, 3.9%, 4.0% | 0.210 s, 2.7%, 2.7% |
| `elimination_setup` | 0.271 s, 5.1%, 5.1% | 0.516 s, 6.5%, 6.6% |
| `elimination_settle` | 0.358 s, 6.7%, 6.7% | 0.392 s, 5.0%, 5.0% |
| Symbolic preprocessing | 0.301 s, 5.6% | 0.274 s, 3.5% |
| Elimination | 3.978 s, 74.0% | 6.486 s, 82.3% |
| Staged call, s | 5.373 | 7.871 |
| Unstaged call, s | 5.349 | 7.768 |

## 3. The go rule at 32 workers

| Term | Threshold | `gf31/mq-dense-20-s20`: inside, against the call | `m31/mq-dense-20-s20`: inside, against the call | By nature? | Meets it on both rows, both readings |
|---|--:|---|---|---|---|
| criteria | 10% | 10.4%, 10.4% | 7.0%, 7.1% | no | no |
| pairs | 10% | 4.1%, 4.1% | 2.7%, 2.8% | the pushes | no |
| selection | 10% | 5.2%, 5.2% | 3.5%, 3.6% | no | no |
| setup | 10% | 5.1%, 5.1% | 6.5%, 6.6% | no | no |
| settle | 10% | 6.7%, 6.7% | 5.0%, 5.0% | no | no |
| extraction + update + other | 10% | 0.6%, 0.6% | 0.9%, 0.9% | `rank` | no |
| setup + settle (entry 1) | 12% | 11.8%, 11.9% | 11.6%, 11.7% | no | no |
| pairs + criteria (entry 2) | 10% | 14.5%, 14.6% | 9.7%, 9.9% | the pushes | no |

Per attempt, the share inside the staged attempt (min–max over the kept attempts):

| Term | `gf31/mq-dense-20-s20` | `m31/mq-dense-20-s20` |
|---|---|---|
| criteria | 10.2%–10.5% | 6.9%–7.1% |
| pairs | 4.0%–4.3% | 2.5%–2.8% |
| selection | 5.1%–5.5% | 3.5%–3.6% |
| setup | 4.8%–5.3% | 6.1%–6.8% |
| settle | 6.6%–6.8% | 4.9%–5.1% |
| extraction + update + other | 0.5%–0.8% | 0.8%–1.0% |
| setup + settle (entry 1) | 11.4%–11.9% | 10.9%–11.8% |
| pairs + criteria (entry 2) | 14.3%–14.9% | 9.6%–9.9% |

## 4. Digests

- `gf31/mq-dense-20-s20`: ad533735dd05288c2d106de55501b9c15b2c06c48464a3d8cf45cb438e5eefea
- `m31/mq-dense-20-s20`: 0446f60142894f712b33017f05e2a4e58026696cf4ec5f4a9c2993b00acbac5e
