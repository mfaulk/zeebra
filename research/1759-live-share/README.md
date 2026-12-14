# Peak RSS versus charged storage (#1759)

[Findings](../../docs/research/live-share-calibration.md). Offline analysis of
[package A](../1732-z0/README.md) at `8acc419b` and
[package R](../1805-row-sized-rules/README.md) at `1e904d50`. Both measured
release builds on the 64-bit Threadripper PRO 5995WX bench host with rustc
1.99.1. No new solver attempts. The script prints SHA-256 for every input.

Run from the repository root with Python 3.

```sh
python3 -B research/1759-live-share/fit.py
python3 -B research/1759-live-share/test_fit.py
```

The MQ-15 discovery record supplies RSS and attempt identity. Its live
count comes from [the issue](https://github.com/mfaulk/zeebra/issues/1759).
The script compares peaks to a hypothetical hard share of 64 GiB. A peak
within a share does not establish that the solver would complete.
