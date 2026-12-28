#!/usr/bin/env python3
"""The finite-field primes of the benchmark panels, in one neutral module.

The corpus tools read these moduli for capability bounds and row inputs. They are the AO-field
primes of `src/grobner/external/corpus.rs` and the guides; the permutation models that used to
declare some of them moved out of this repository (#2533), and this module is what the campaign
tools read instead (#2532). It holds no cipher implementation beside the numbers.
"""

BABYBEAR = 2**31 - 2**27 + 1
GOLDILOCKS = 2**64 - 2**32 + 1
KOALABEAR = 2**31 - 2**24 + 1
MERSENNE31 = 2**31 - 1
W59 = 2**64 - 59
