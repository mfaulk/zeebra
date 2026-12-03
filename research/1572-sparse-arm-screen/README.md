# #1572: the 31-bit sparse arm's standalone screen

The note is [`docs/research/m38-sparse-arm-screen.md`](../../docs/research/m38-sparse-arm-screen.md).

| File | What |
|---|---|
| `eco-13.sample`, `katsura-12.sample` | Pivot samples at 2³¹ − 1 from serial signature runs, about 90,000 products each in windows of 4 applications. Written by `sparse_arm_screen --families eco-13,katsura-12 --products 100000 --window 4 --dump DIR` at `ee4d5b7e`; the capture is deterministic. Read by the example's tests and by `--samples` |
| `manifest.py` | The bench-job manifest for the screen (note §5) |
| `verdict.py` | The go rule over a job's attempts, or over saved stdout lines (`--lines`) |
| `mac-direction.json` | The laptop's one direction read (note §6): the harness's last stdout line |
