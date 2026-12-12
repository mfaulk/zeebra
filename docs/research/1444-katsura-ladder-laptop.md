# Katsura at 14 to 16 variables, laptop-stage preparation (#1444)

**Verdict:** pending. The inputs, identities and small-rung invariant checks passed. Every run at 14 variables and above is still open.

**Status:** laptop stage complete, 2026-12-11.

**Checked at:** Zeebra `6f22e1e76cce3726cb87d61c2221fd2126ea1025`, Linux x86-64 bench host, Rust 1.99.1 release build with `research-sigf4`, eight workers, unpinned. msolve 0.11.0 supplies the independent exact basis. This note publishes no timing. [Recipe and records](../../research/1444-katsura-ladder/README.md)

`katsura-N` has N variables here and in the gamba corpus (`katN`); the literature usually calls it Katsura-(N − 1).

## Inputs

The five frozen #1442 rows regenerate with their identities, and `m33_qualify` and `sig_f4_study --generate` give the same normalized input at 13, 14, 15 and 16 variables over 2⁶⁴ − 353, 2³¹ − 1 and GF(32003). The six gamba fixtures `kat13`, `kat14` and `kat15` at GF(32003) and 2³¹ − 1 have the generated equations, up to variable names and generator order, at fixture revision `f18c2db3a288f20f63f752b44e0171cf1cb86163`. The corpus has no `kat16`, so Katsura-16 rests on the two generators agreeing.

The issue fixes one second-field row before any run, Katsura-14 over 2³¹ − 1. It is now in the campaign manifest as `katsura-14@m31`, on the discovery tier. The second-field row for the largest completed rung is added when that rung is known.

| Row | Role | Normalized input digest |
|---|---|---|
| katsura-7@wide64 | smoke | `279f03c56d7dfff8f12f6e0636cf0f1f8fae184e26b2a32d24ba3e876ec401d1` |
| katsura-13@wide64 | quoted | `e25b9f34f47480530d1721ae60d1c81f86d6608f77edcebf21b240009a22b28b` |
| katsura-14@wide64 | initial | `fe62811a6994cf584475c836a4e03f51cb65b1e53579a54d9bda7c4eae929b03` |
| katsura-14@m31 | initial | `7d572e7d28e4921a837b050e686d16a804a1c08267435117cfe489241a2903ec` |
| katsura-15@wide64 | next | `740d7d1783553e7ff70dc05487855787cbfb259be80223c610087b6541764c2d` |
| katsura-16@wide64 | stretch | `c4da6d48e598c15532dcb9d221e1f8893a015f06d7e8ffe523da820989d41fea` |

## The invariant on small rungs

The quotient dimension of Katsura-N is 2^(N − 1). At 7 to 10 variables and at both campaign fields, conventional F4, forced signature F4 and the dispatcher returned one reduced grevlex basis per row, and the standard monomials counted to 2^(N − 1). The 2³¹ − 1 bases equal exact msolve's by digest. The dispatcher took the signature route on all eight.

| Control | Basis elements | Quotient dimension | msolve |
|---|---:|---:|---|
| katsura-7 at 2⁶⁴ − 353 and 2³¹ − 1 | 41 | 64 | agrees at 2³¹ − 1 |
| katsura-8, both fields | 74 | 128 | agrees at 2³¹ − 1 |
| katsura-9, both fields | 143 | 256 | agrees at 2³¹ − 1 |
| katsura-10, both fields | 272 | 512 | agrees at 2³¹ − 1 |

This checks the counting path (`m33_qualify --quotient-cap`) and the family's definition at both characteristics. It does not assert the invariant at 14 to 16 variables: that needs each rung's completed basis, and the expected values there are 8,192, 16,384 and 32,768.

## Bench-host follow-up

Katsura-13 is a quoted M36 and M37 row and was not run. Still open, all on the bench host: the Katsura-14 record at the present default limits and the one at explicit limits, Katsura-15 and the conditional Katsura-16 under the promotion rule, the dimension asserted on each completed rung, the digest against grobx at both fields and msolve at 2³¹ − 1, and the 1, 4 and 16 worker confirmation. [Issue #1444](https://github.com/mfaulk/zeebra/issues/1444)
